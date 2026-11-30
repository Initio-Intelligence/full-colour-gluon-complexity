import GluonHardness.DepolarizationMixing
import GluonHardness.GraphBounds
import GluonHardness.MixingPrecision

/-!
# Actual dipole words and conservative mixing-error bounds

Local adjoint matrices are embedded explicitly in the full tensor state
space. All estimates use matrix entries and finite sums; no trace-norm
estimate or product-state premise is assumed.
-/

namespace Color.DipoleWordBounds

open DepolarizationMixing
open scoped Matrix MatrixOrder ComplexOrder

abbrev StateMatrix (r : ℕ) := Matrix (StateConfiguration r) (StateConfiguration r) ℂ

def EntryBound {r : ℕ} (A : StateMatrix r) (M : ℝ) : Prop :=
  ∀ x y, ‖A x y‖ ≤ M

/-- The actual normalized adjoint entries have modulus at most one. -/
theorem adjoint_entry_bound (a i j : ColorIndex) :
    ‖AdjointColor.adjointMatrix a i j‖ ≤ 1 := by
  rw [AdjointColor.adjointMatrix_eq, norm_div, norm_mul]
  norm_num [Complex.norm_real, Real.norm_eq_abs]
  have h := abs_interpret_G_le_two a i j
  linarith

/-- The adjoint generator acts on site `i`, with identity on every other site. -/
noncomputable def localAdjoint {r : ℕ} (i : Fin r) (a : ColorIndex) : StateMatrix r := by
  classical
  exact fun x y => if ∀ s : Fin r, s ≠ i → x s = y s then
    AdjointColor.adjointMatrix a (x i) (y i) else 0

theorem localAdjoint_entry_bound {r : ℕ} (i : Fin r) (a : ColorIndex) :
    EntryBound (localAdjoint i a) 1 := by
  classical
  intro x y
  unfold localAdjoint
  split
  · exact adjoint_entry_bound a (x i) (y i)
  · simp

/-- A finite matrix-product entry estimate in dimension `8^r`. -/
theorem mul_entry_bound {r : ℕ} (A B : StateMatrix r) (MA MB : ℝ)
    (hMA : 0 ≤ MA) (hA : EntryBound A MA) (hB : EntryBound B MB) :
    EntryBound (A * B) ((8 : ℝ) ^ r * MA * MB) := by
  intro x y
  rw [Matrix.mul_apply]
  calc
    _ ≤ ∑ z : StateConfiguration r, ‖A x z * B z y‖ := norm_sum_le _ _
    _ ≤ ∑ _z : StateConfiguration r, MA * MB := by
      apply Finset.sum_le_sum
      intro z hz
      rw [norm_mul]
      exact mul_le_mul (hA x z) (hB z y) (norm_nonneg _) hMA
    _ = _ := by simp [StateConfiguration]; ring

theorem sandwich_entry_bound {r : ℕ} (A O B : StateMatrix r) (M : ℝ)
    (hM : 0 ≤ M) (hA : EntryBound A 1) (hO : EntryBound O M) (hB : EntryBound B 1) :
    EntryBound (A * O * B) (((8 : ℝ) ^ r) ^ 2 * M) := by
  have hAO : EntryBound (A * O) ((8 : ℝ) ^ r * M) := by
    simpa using mul_entry_bound A O 1 M (by norm_num) hA hO
  have h := mul_entry_bound (A * O) B ((8 : ℝ) ^ r * M) 1
    (mul_nonneg (by positivity) hM) hAO hB
  convert h using 1
  ring

/-- The actual symmetrized dipole map on an observable. -/
noncomputable def dipoleMap {r : ℕ} (i j : Fin r) (O : StateMatrix r) : StateMatrix r :=
  ∑ a : ColorIndex,
    (localAdjoint i a * O * localAdjoint j a + localAdjoint j a * O * localAdjoint i a)

noncomputable def wordCap (r : ℕ) : ℝ := 16 * ((8 : ℝ) ^ r) ^ 2

theorem wordCap_nonneg (r : ℕ) : 0 ≤ wordCap r := by unfold wordCap; positivity

theorem dipole_entry_bound {r : ℕ} (i j : Fin r) (O : StateMatrix r) (M : ℝ)
    (hM : 0 ≤ M) (hO : EntryBound O M) :
    EntryBound (dipoleMap i j O) (wordCap r * M) := by
  intro x y
  simp only [dipoleMap, Matrix.sum_apply, Matrix.add_apply]
  calc
    _ ≤ ∑ a : ColorIndex,
        ‖(localAdjoint i a * O * localAdjoint j a) x y +
          (localAdjoint j a * O * localAdjoint i a) x y‖ := norm_sum_le _ _
    _ ≤ ∑ _a : ColorIndex, 2 * ((8 : ℝ) ^ r) ^ 2 * M := by
      apply Finset.sum_le_sum
      intro a ha
      have h1 := sandwich_entry_bound (localAdjoint i a) O (localAdjoint j a) M hM
        (localAdjoint_entry_bound i a) hO (localAdjoint_entry_bound j a) x y
      have h2 := sandwich_entry_bound (localAdjoint j a) O (localAdjoint i a) M hM
        (localAdjoint_entry_bound j a) hO (localAdjoint_entry_bound i a) x y
      have h3 := norm_add_le ((localAdjoint i a * O * localAdjoint j a) x y)
        ((localAdjoint j a * O * localAdjoint i a) x y)
      linarith
    _ = wordCap r * M := by simp [ColorIndex, wordCap]; ring

/-- An actual ordered dipole word, applied recursively to the identity observable. -/
noncomputable def wordObservable {r : ℕ} : List (Fin r × Fin r) → StateMatrix r
  | [] => 1
  | ij :: w => dipoleMap ij.1 ij.2 (wordObservable w)

theorem word_entry_bound {r : ℕ} (w : List (Fin r × Fin r)) :
    EntryBound (wordObservable w) (wordCap r ^ w.length) := by
  induction w with
  | nil =>
    intro x y
    simp [wordObservable, Matrix.one_apply]
    split <;> norm_num
  | cons ij w ih =>
    have h := dipole_entry_bound ij.1 ij.2 (wordObservable w) (wordCap r ^ w.length)
      (pow_nonneg (wordCap_nonneg r) _) ih
    simpa only [wordObservable, List.length_cons, pow_succ, mul_comm] using h

/-- A trace-pairing estimate using only finite matrix-entry bounds. -/
theorem trace_product_bound {r : ℕ} (A B : StateMatrix r) (MA MB : ℝ)
    (hMA : 0 ≤ MA) (hA : EntryBound A MA) (hB : EntryBound B MB) :
    ‖Matrix.trace (A * B)‖ ≤ ((8 : ℝ) ^ r) ^ 2 * MA * MB := by
  have hp := mul_entry_bound A B MA MB hMA hA hB
  change ‖∑ x : StateConfiguration r, (A * B) x x‖ ≤ _
  calc
    _ ≤ ∑ x : StateConfiguration r, ‖(A * B) x x‖ := norm_sum_le _ _
    _ ≤ ∑ _x : StateConfiguration r, (8 : ℝ) ^ r * MA * MB :=
      Finset.sum_le_sum (fun x hx => hp x x)
    _ = _ := by simp [StateConfiguration]; ring

theorem trace_pairing_difference {r : ℕ} (A B O : StateMatrix r) (ε M : ℝ)
    (hε : 0 ≤ ε) (hD : EntryBound (A - B) ε) (hO : EntryBound O M) :
    ‖Matrix.trace (A * O) - Matrix.trace (B * O)‖ ≤ ((8 : ℝ) ^ r) ^ 2 * ε * M := by
  rw [← Matrix.trace_sub, ← sub_mul]
  exact trace_product_bound (A - B) O ε M hε hD hO

/-- The actual maximally mixed matrix on the full tensor state space. -/
noncomputable def maximallyMixed (r : ℕ) : StateMatrix r := (1 / (8 : ℂ) ^ r) • 1

theorem maximallyMixed_pairing {r : ℕ} (O : StateMatrix r) :
    Matrix.trace (maximallyMixed r * O) = Matrix.trace O / (8 : ℂ) ^ r := by
  simp [maximallyMixed, Matrix.trace_smul,
    smul_eq_mul, div_eq_mul_inv, mul_comm]

/-- An actual dipole-word expectation approaches its maximally mixed value
for every PSD trace-one input on the full correlated state space. -/
theorem mixed_word_error {r : ℕ} (w : List (Fin r × Fin r)) (k : ℕ)
    (ρ : StateMatrix r) (hρ : ρ.PosSemidef) (ht : Matrix.trace ρ = 1) :
    ‖Matrix.trace (tensorPowerOnMatrix r k ρ * wordObservable w) -
        Matrix.trace (wordObservable w) / (8 : ℂ) ^ r‖ ≤
      (8 : ℝ) ^ (2 * r) * (16 * (8 : ℝ) ^ (2 * r)) ^ w.length *
        (4 * (r : ℝ) * 320 ^ r * (1 / 2 : ℝ) ^ k) := by
  have hD : EntryBound (tensorPowerOnMatrix r k ρ - maximallyMixed r)
      (4 * (r : ℝ) * 320 ^ r * (1 / 2 : ℝ) ^ k) := by
    intro x y
    simpa only [Matrix.sub_apply, maximallyMixed] using
      correlated_density_mixing r k ρ hρ ht x y
  have h := trace_pairing_difference (tensorPowerOnMatrix r k ρ) (maximallyMixed r)
    (wordObservable w) (4 * (r : ℝ) * 320 ^ r * (1 / 2 : ℝ) ^ k)
    (wordCap r ^ w.length) (by positivity) hD (word_entry_bound w)
  rw [maximallyMixed_pairing] at h
  calc
    _ ≤ ((8 : ℝ) ^ r) ^ 2 *
        (4 * (r : ℝ) * 320 ^ r * (1 / 2 : ℝ) ^ k) * wordCap r ^ w.length := h
    _ = _ := by
      simp only [wordCap, ← pow_mul, Nat.mul_comm r 2]
      ring

/-- The proved polynomial guard achieves any requested dyadic accuracy for
actual dipole-word expectations and arbitrary correlated density inputs. -/
theorem mixed_word_error_le_dyadic {r : ℕ} (w : List (Fin r × Fin r)) (L k : ℕ)
    (ρ : StateMatrix r) (hρ : ρ.PosSemidef) (ht : Matrix.trace ρ = 1)
    (hk : L + mixingGuard r w.length ≤ k) :
    ‖Matrix.trace (tensorPowerOnMatrix r k ρ * wordObservable w) -
        Matrix.trace (wordObservable w) / (8 : ℂ) ^ r‖ ≤ (1 / 2 : ℝ) ^ L :=
  (mixed_word_error w k ρ hρ ht).trans (mixing_error_le_dyadic r w.length L k hk)

/-- In particular, the explicit cutoff `L + (6r+4)m + 16r + 2` suffices. -/
theorem mixed_word_error_at_cutoff {r : ℕ} (w : List (Fin r × Fin r)) (L : ℕ)
    (ρ : StateMatrix r) (hρ : ρ.PosSemidef) (ht : Matrix.trace ρ = 1) :
    ‖Matrix.trace
        (tensorPowerOnMatrix r (L + mixingGuard r w.length) ρ * wordObservable w) -
        Matrix.trace (wordObservable w) / (8 : ℂ) ^ r‖ ≤ (1 / 2 : ℝ) ^ L :=
  mixed_word_error_le_dyadic w L (L + mixingGuard r w.length) ρ hρ ht le_rfl

#print axioms adjoint_entry_bound
#print axioms localAdjoint_entry_bound
#print axioms dipole_entry_bound
#print axioms word_entry_bound
#print axioms trace_pairing_difference
#print axioms mixed_word_error
#print axioms mixed_word_error_le_dyadic
#print axioms mixed_word_error_at_cutoff

end Color.DipoleWordBounds
