import GluonHardness.Depolarization
import GluonHardness.GadgetSelection
import GluonHardness.DensityBounds
import Mathlib.Analysis.Complex.Basic

/-!
# Quantitative convergence of the actual depolarizing kernel

The entry bounds below are derived from the concrete projector tables and
the checked spectrum. No density-matrix or input-entry bound is assumed
without appearing as an explicit hypothesis.
-/

namespace Color.DepolarizationMixing

open GadgetPowers Depolarization
open scoped Matrix MatrixOrder ComplexOrder

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Exact integer bounds on every entry of every actual scaled projector. -/
theorem scaledProjector_entry_bound : ∀ j : Fin 5, ∀ a b c d : ColorIndex,
    (scaledProjector j a b c d).1.natAbs +
      2 * (scaledProjector j a b c d).2.natAbs ≤ 120 := by
  decide +kernel

/-- A simple real bound on the exact integer-pair interpretation. -/
theorem interpret_abs_le_weight (x : ZRoot3) :
    |interpret x| ≤ ((x.1.natAbs + 2 * x.2.natAbs : ℕ) : ℝ) := by
  have hs : |Real.sqrt (3 : ℝ)| ≤ 2 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg 3)]
    have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    nlinarith
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_natAbs, Int.cast_abs]
  unfold interpret
  calc
    _ ≤ |(x.1 : ℝ)| + |(x.2 : ℝ) * Real.sqrt 3| := abs_add_le _ _
    _ = |(x.1 : ℝ)| + |(x.2 : ℝ)| * |Real.sqrt 3| := by rw [abs_mul]
    _ ≤ |(x.1 : ℝ)| + 2 * |(x.2 : ℝ)| := by
      have h := mul_le_mul_of_nonneg_left hs (abs_nonneg (x.2 : ℝ))
      linarith

/-- Every actual normalized projector entry has absolute value at most one. -/
theorem projector_entry_bound (s : Fin 5) (i j : PairIndex) :
    |projectorMatrix s i j| ≤ 1 := by
  have hb := scaledProjector_entry_bound s i.1 i.2 j.1 j.2
  have hw := interpret_abs_le_weight (scaledProjector s i.1 i.2 j.1 j.2)
  have hr : |interpret (scaledProjector s i.1 i.2 j.1 j.2)| ≤ 120 :=
    hw.trans (by exact_mod_cast hb)
  change |(120 : ℝ)⁻¹ * interpret (scaledProjector s i.1 i.2 j.1 j.2)| ≤ 1
  rw [abs_mul]
  norm_num
  linarith

theorem spectral_entry_bound (k : ℕ) (s : Fin 5) (hs : s ≠ 0) (i j : PairIndex) :
    |phiEigenvalue s ^ k * projectorMatrix s i j| ≤ (1 / 2 : ℝ) ^ k := by
  rw [abs_mul, abs_pow]
  calc
    _ ≤ |phiEigenvalue s| ^ k * 1 :=
      mul_le_mul_of_nonneg_left (projector_entry_bound s i j)
        (pow_nonneg (abs_nonneg _) _)
    _ ≤ (1 / 2 : ℝ) ^ k := by
      rw [mul_one]
      exact pow_le_pow_left₀ (abs_nonneg _) (nonSinglet_eigenvalue_bound s hs) k

/-- Uniform entrywise convergence of the actual channel kernel to the actual
singlet projector. The bound also holds for the zero power. -/
theorem phi_entry_error (k : ℕ) (i j : PairIndex) :
    |(phiMatrix ^ k - projectorMatrix 0) i j| ≤ 4 * (1 / 2 : ℝ) ^ k := by
  have he : (phiMatrix ^ k - projectorMatrix 0) i j =
      ∑ s : Fin 4, phiEigenvalue s.succ ^ k * projectorMatrix s.succ i j := by
    rw [phiMatrix_power, Fin.sum_univ_succ]
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, show phiEigenvalue 0 = 1 by rfl,
      one_pow, one_mul, add_sub_cancel_left]
  rw [he]
  calc
    _ ≤ ∑ s : Fin 4, |phiEigenvalue s.succ ^ k * projectorMatrix s.succ i j| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _s : Fin 4, (1 / 2 : ℝ) ^ k := by
      apply Finset.sum_le_sum
      intro s hs
      exact spectral_entry_bound k s.succ (Fin.succ_ne_zero s) i j
    _ = 4 * (1 / 2 : ℝ) ^ k := by simp

/-- A uniform bound used below for products of local channel entries. -/
theorem phi_entry_bound (k : ℕ) (i j : PairIndex) : |(phiMatrix ^ k) i j| ≤ 5 := by
  have he := phi_entry_error k i j
  have hp := projector_entry_bound 0 i j
  have ht : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have ha := abs_add_le ((phiMatrix ^ k) i j - projectorMatrix 0 i j) (projectorMatrix 0 i j)
  simp only [Matrix.sub_apply] at he
  rw [sub_add_cancel] at ha
  linarith

/-- A conservative telescoping bound for products of bounded entries. -/
theorem abs_prod_sub_prod_bound (r : ℕ) (f g : Fin r → ℝ) (ε : ℝ)
    (hε : 0 ≤ ε) (hf : ∀ i, |f i| ≤ 5) (hg : ∀ i, |g i| ≤ 5)
    (he : ∀ i, |f i - g i| ≤ ε) :
    |(∏ i, f i) - ∏ i, g i| ≤ (r : ℝ) * 5 ^ r * ε := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hi := ih (fun i => f i.succ) (fun i => g i.succ)
      (fun i => hf i.succ) (fun i => hg i.succ) (fun i => he i.succ)
    have hgp : |∏ i : Fin r, g i.succ| ≤ (5 : ℝ) ^ r := by
      rw [Finset.abs_prod]
      calc
        _ ≤ ∏ _i : Fin r, (5 : ℝ) :=
          Finset.prod_le_prod₀ (fun i hi => abs_nonneg _) (fun i hi => hg i.succ)
        _ = _ := by simp
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    calc
      _ = |f 0 * ((∏ i : Fin r, f i.succ) - ∏ i : Fin r, g i.succ) +
          (f 0 - g 0) * ∏ i : Fin r, g i.succ| := by congr 1; ring
      _ ≤ |f 0| * |(∏ i : Fin r, f i.succ) - ∏ i : Fin r, g i.succ| +
          |f 0 - g 0| * |∏ i : Fin r, g i.succ| := by
        simpa only [abs_mul] using abs_add_le
          (f 0 * ((∏ i : Fin r, f i.succ) - ∏ i : Fin r, g i.succ))
          ((f 0 - g 0) * ∏ i : Fin r, g i.succ)
      _ ≤ 5 * ((r : ℝ) * 5 ^ r * ε) + ε * 5 ^ r := by
        exact add_le_add (mul_le_mul (hf 0) hi (abs_nonneg _) (by norm_num))
          (mul_le_mul (he 0) hgp (abs_nonneg _) hε)
      _ ≤ ((r + 1 : ℕ) : ℝ) * 5 ^ (r + 1) * ε := by
        rw [Nat.cast_add, Nat.cast_one, pow_succ]
        have hn : 0 ≤ (5 : ℝ) ^ r * ε := mul_nonneg (by positivity) hε
        nlinarith

/-- Matrix-entry configurations for `r` sites, allowing arbitrary correlations. -/
abbrev Configuration (r : ℕ) := Fin r → PairIndex

/-- The actual tensor product of `r` copies of the `k`th channel power. -/
noncomputable def tensorPowerKernel (r k : ℕ) (x y : Configuration r) : ℝ :=
  ∏ s : Fin r, (phiMatrix ^ k) (x s) (y s)

/-- The tensor product of the actual singlet projectors. -/
noncomputable def tensorLimitKernel (r : ℕ) (x y : Configuration r) : ℝ :=
  ∏ s : Fin r, projectorMatrix 0 (x s) (y s)

/-- The limiting local projector is the concrete `U/8` kernel. -/
theorem singlet_entry (i j : PairIndex) :
    projectorMatrix 0 i j =
      (if i.1 = i.2 ∧ j.1 = j.2 then (1 : ℝ) else 0) / 8 := by
  have h := GadgetSelection.normalizedProjector_zero i.1 i.2 j.1 j.2
  change projectorMatrix 0 i j = interpretTensor cupCap i.1 i.2 j.1 j.2 / 8 at h
  rw [h]
  by_cases hd : i.1 = i.2 ∧ j.1 = j.2 <;>
    simp [interpretTensor, cupCap, interpret, hd]

theorem tensorLimitKernel_formula (r : ℕ) (x y : Configuration r) :
    tensorLimitKernel r x y = ∏ s : Fin r,
      (if (x s).1 = (x s).2 ∧ (y s).1 = (y s).2 then (1 : ℝ) else 0) / 8 := by
  simp only [tensorLimitKernel, singlet_entry]

/-- Quantitative entrywise convergence of the full `r`-fold kernel. -/
theorem tensor_kernel_error (r k : ℕ) (x y : Configuration r) :
    |tensorPowerKernel r k x y - tensorLimitKernel r x y| ≤
      (r : ℝ) * 5 ^ r * (4 * (1 / 2 : ℝ) ^ k) := by
  apply abs_prod_sub_prod_bound r
  · positivity
  · intro s
    exact phi_entry_bound k (x s) (y s)
  · intro s
    have h := projector_entry_bound 0 (x s) (y s)
    linarith
  · intro s
    exact phi_entry_error k (x s) (y s)

/-- Apply the tensor-product power kernel to an arbitrary complex entry vector. -/
noncomputable def tensorPowerAction (r k : ℕ) (v : Configuration r → ℂ)
    (x : Configuration r) : ℂ :=
  ∑ y : Configuration r, (tensorPowerKernel r k x y : ℂ) * v y

noncomputable def tensorLimitAction (r : ℕ) (v : Configuration r → ℂ)
    (x : Configuration r) : ℂ :=
  ∑ y : Configuration r, (tensorLimitKernel r x y : ℂ) * v y

/-- An output-entry bound for every complex input, including correlated inputs.
The input-entry bound is an explicit premise, not inferred from an unformalized
density-matrix assertion. -/
theorem tensor_action_error (r k : ℕ) (v : Configuration r → ℂ) (M : ℝ)
    (hv : ∀ y, ‖v y‖ ≤ M) (x : Configuration r) :
    ‖tensorPowerAction r k v x - tensorLimitAction r v x‖ ≤
      4 * (r : ℝ) * 320 ^ r * M * (1 / 2 : ℝ) ^ k := by
  have he : tensorPowerAction r k v x - tensorLimitAction r v x =
      ∑ y : Configuration r,
        ((tensorPowerKernel r k x y - tensorLimitKernel r x y : ℝ) : ℂ) * v y := by
    unfold tensorPowerAction tensorLimitAction
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro y hy
    push_cast
    ring
  rw [he]
  calc
    _ ≤ ∑ y : Configuration r,
        ‖((tensorPowerKernel r k x y - tensorLimitKernel r x y : ℝ) : ℂ) * v y‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _y : Configuration r,
        ((r : ℝ) * 5 ^ r * (4 * (1 / 2 : ℝ) ^ k)) * M := by
      apply Finset.sum_le_sum
      intro y hy
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (tensor_kernel_error r k x y) (hv y) (norm_nonneg _) (by positivity)
    _ = 4 * (r : ℝ) * 320 ^ r * M * (1 / 2 : ℝ) ^ k := by
      have hc : Fintype.card (Configuration r) = 64 ^ r := by
        simp [Configuration, PairIndex]
      rw [Finset.sum_const, Finset.card_univ, hc]
      simp only [nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      rw [show (320 : ℝ) = 64 * 5 by norm_num, mul_pow]
      ring

abbrev StateConfiguration (r : ℕ) := Fin r → Fin 8

def pairConfiguration {r : ℕ} (a b : StateConfiguration r) : Configuration r :=
  fun s => (a s, b s)

def vectorize {r : ℕ} (ρ : Matrix (StateConfiguration r) (StateConfiguration r) ℂ) :
    Configuration r → ℂ := fun y => ρ (fun s => (y s).1) (fun s => (y s).2)

noncomputable def tensorPowerOnMatrix (r k : ℕ)
    (ρ : Matrix (StateConfiguration r) (StateConfiguration r) ℂ) :
    Matrix (StateConfiguration r) (StateConfiguration r) ℂ := fun a b =>
  tensorPowerAction r k (vectorize ρ) (pairConfiguration a b)

noncomputable def tensorLimitOnMatrix (r : ℕ)
    (ρ : Matrix (StateConfiguration r) (StateConfiguration r) ℂ) :
    Matrix (StateConfiguration r) (StateConfiguration r) ℂ := fun a b =>
  tensorLimitAction r (vectorize ρ) (pairConfiguration a b)

/-- The input is an actual arbitrary PSD trace-one matrix on the full tensor
space. Its entry bound is proved from those premises by `density_entry_bound`. -/
theorem correlated_density_entry_error (r k : ℕ)
    (ρ : Matrix (StateConfiguration r) (StateConfiguration r) ℂ)
    (hρ : ρ.PosSemidef) (ht : Matrix.trace ρ = 1) (a b : StateConfiguration r) :
    ‖tensorPowerOnMatrix r k ρ a b - tensorLimitOnMatrix r ρ a b‖ ≤
      4 * (r : ℝ) * 320 ^ r * (1 / 2 : ℝ) ^ k := by
  have hv : ∀ y : Configuration r, ‖vectorize ρ y‖ ≤ (1 : ℝ) := by
    intro y
    exact density_entry_bound ρ hρ ht _ _
  simpa only [tensorPowerOnMatrix, tensorLimitOnMatrix, mul_one] using
    tensor_action_error r k (vectorize ρ) 1 hv (pairConfiguration a b)

theorem tensorLimitKernel_rows (r : ℕ) (a b c d : StateConfiguration r) :
    tensorLimitKernel r (pairConfiguration a b) (pairConfiguration c d) =
      (if a = b ∧ c = d then (1 : ℝ) else 0) / (8 : ℝ) ^ r := by
  classical
  by_cases hab : a = b
  · subst b
    by_cases hcd : c = d
    · subst d
      simp [tensorLimitKernel, singlet_entry, pairConfiguration]
    · have hex : ∃ s, c s ≠ d s := by
        by_contra h
        push_neg at h
        exact hcd (funext h)
      obtain ⟨s, hs⟩ := hex
      simp only [hcd, and_false, if_false, zero_div]
      unfold tensorLimitKernel
      apply Finset.prod_eq_zero (Finset.mem_univ s)
      simp [singlet_entry, pairConfiguration, hs]
  · have hex : ∃ s, a s ≠ b s := by
      by_contra h
      push_neg at h
      exact hab (funext h)
    obtain ⟨s, hs⟩ := hex
    simp only [hab, false_and, if_false, zero_div]
    unfold tensorLimitKernel
    apply Finset.prod_eq_zero (Finset.mem_univ s)
    simp [singlet_entry, pairConfiguration, hs]

/-- The tensor-product singlet limit acts as the actual completely depolarizing
formula on every matrix, including correlated ones. -/
theorem tensorLimitOnMatrix_eq_depolarized (r : ℕ)
    (ρ : Matrix (StateConfiguration r) (StateConfiguration r) ℂ) :
    tensorLimitOnMatrix r ρ =
      (Matrix.trace ρ / (8 : ℂ) ^ r) • (1 : Matrix (StateConfiguration r) (StateConfiguration r) ℂ) := by
  classical
  ext a b
  let e : Configuration r ≃ StateConfiguration r × StateConfiguration r :=
    Equiv.arrowProdEquivProdArrow (Fin r) (fun _ => Fin 8) (fun _ => Fin 8)
  have hr : tensorLimitOnMatrix r ρ a b =
      ∑ cd : StateConfiguration r × StateConfiguration r,
        (tensorLimitKernel r (pairConfiguration a b)
          (pairConfiguration cd.1 cd.2) : ℂ) * ρ cd.1 cd.2 := by
    exact (e.symm.sum_comp (fun y =>
      (tensorLimitKernel r (pairConfiguration a b) y : ℂ) * vectorize ρ y)).symm
  rw [hr, Fintype.sum_prod_type]
  by_cases hab : a = b
  · subst b
    simp [tensorLimitKernel_rows, Matrix.trace, Matrix.diag,
      Matrix.smul_apply, smul_eq_mul, apply_ite, ite_mul,
      div_mul_eq_mul_div, ← Finset.sum_div]
  · simp [tensorLimitKernel_rows, hab, Matrix.smul_apply, smul_eq_mul]

/-- Quantitative entrywise convergence to the maximally mixed matrix for every
correlated PSD trace-one input. No product-state assumption is present. -/
theorem correlated_density_mixing (r k : ℕ)
    (ρ : Matrix (StateConfiguration r) (StateConfiguration r) ℂ)
    (hρ : ρ.PosSemidef) (ht : Matrix.trace ρ = 1) (a b : StateConfiguration r) :
    ‖tensorPowerOnMatrix r k ρ a b -
      (((1 : ℂ) / 8 ^ r) • (1 : Matrix (StateConfiguration r) (StateConfiguration r) ℂ)) a b‖ ≤
        4 * (r : ℝ) * 320 ^ r * (1 / 2 : ℝ) ^ k := by
  have h := correlated_density_entry_error r k ρ hρ ht a b
  rw [tensorLimitOnMatrix_eq_depolarized, ht] at h
  exact h

#print axioms scaledProjector_entry_bound
#print axioms projector_entry_bound
#print axioms phi_entry_error
#print axioms phi_entry_bound
#print axioms abs_prod_sub_prod_bound
#print axioms tensor_kernel_error
#print axioms tensor_action_error
#print axioms tensorLimitOnMatrix_eq_depolarized
#print axioms correlated_density_mixing

end Color.DepolarizationMixing
