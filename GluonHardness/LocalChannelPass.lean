import GluonHardness.ChannelIteration
import GluonHardness.TensorProductAlgebra
import Mathlib.Data.List.FinRange

/-! Sequential application of the actual one-site adjoint channels. -/
noncomputable section
namespace Color.LocalChannelPass
open ChannelIteration DipoleWordBounds DepolarizationMixing ThreeLayerTrace AdjointColor
open scoped Matrix MatrixOrder ComplexOrder

theorem localAdjoint_hermitian {r : ℕ} (i : Fin r) (a : ColorIndex) :
    (localAdjoint i a).conjTranspose = localAdjoint i a := by
  classical
  ext x y
  simp only [Matrix.conjTranspose_apply, localAdjoint]
  by_cases h : ∀ s : Fin r, s ≠ i → x s = y s
  · have h' : ∀ s : Fin r, s ≠ i → y s = x s := fun s hs => (h s hs).symm
    rw [if_pos h, if_pos h']
    exact adjoint_hermitian a (x i) (y i)
  · have h' : ¬ ∀ s : Fin r, s ≠ i → y s = x s := by
      intro hh
      exact h (fun s hs => (hh s hs).symm)
    rw [if_neg h, if_neg h']
    exact map_zero (starRingEnd ℂ)

/-- One actual local adjoint-conjugation channel with Casimir normalization. -/
def localChannel {r : ℕ} (i : Fin r) (ρ : StateMatrix r) : StateMatrix r :=
  (1 / (3 : ℂ)) • ∑ a : ColorIndex,
    localAdjoint i a * ρ * (localAdjoint i a).conjTranspose

theorem localChannel_eq {r : ℕ} (i : Fin r) (ρ : StateMatrix r) :
    localChannel i ρ = (1 / (3 : ℂ)) • ∑ a : ColorIndex,
      localAdjoint i a * ρ * localAdjoint i a := by
  simp only [localChannel, localAdjoint_hermitian]

/-- A scheduled sequence: position zero is the outermost channel. -/
def scheduledPass {r : ℕ} : {n : ℕ} → (Fin n → Fin r) → StateMatrix r → StateMatrix r
  | 0, _, ρ => ρ
  | n + 1, sites, ρ => localChannel (sites 0) (scheduledPass (fun j : Fin n => sites j.succ) ρ)

def krausWord {r n : ℕ} (sites : Fin n → Fin r) (labels : Fin n → ColorIndex) : StateMatrix r :=
  (List.ofFn (fun j => localAdjoint (sites j) (labels j))).prod

theorem krausWord_succ {r n : ℕ} (sites : Fin (n+1) → Fin r)
    (labels : Fin (n+1) → ColorIndex) :
    krausWord sites labels = localAdjoint (sites 0) (labels 0) *
      krausWord (fun j => sites j.succ) (fun j => labels j.succ) := by
  simp [krausWord, List.ofFn_succ]

theorem sum_labels_succ {n : ℕ} {A : Type*} [AddCommMonoid A]
    (f : (Fin (n+1) → ColorIndex) → A) :
    (∑ t, f t) = ∑ a : ColorIndex, ∑ t : Fin n → ColorIndex, f (Fin.cons a t) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => ColorIndex)).sum_comp f]
  rw [Fintype.sum_prod_type]
  rfl

/-- Direct finite Kraus expansion of the recursively scheduled local channels. -/
theorem scheduledPass_expansion {r n : ℕ} (sites : Fin n → Fin r) (ρ : StateMatrix r) :
    scheduledPass sites ρ = (1 / (3 : ℂ)^n) • ∑ labels : Fin n → ColorIndex,
      krausWord sites labels * ρ * (krausWord sites labels).conjTranspose := by
  induction n with
  | zero => simp [scheduledPass, krausWord]
  | succ n ih =>
    rw [scheduledPass, ih, localChannel_eq, sum_labels_succ]
    simp only [krausWord_succ, Fin.cons_zero, Fin.cons_succ,
      Matrix.conjTranspose_mul, localAdjoint_hermitian]
    simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
      ← Finset.smul_sum, smul_smul]
    have hc : (1 / (3 : ℂ)) * (1 / (3 : ℂ)^n) = 1 / (3 : ℂ)^(n+1) := by
      simp [pow_succ, div_eq_mul_inv]
    rw [hc]
    apply congrArg (fun A : StateMatrix r => (1 / (3 : ℂ)^(n+1)) • A)
    apply Finset.sum_congr rfl
    intro a ha
    apply Finset.sum_congr rfl
    intro labels hl
    simp only [mul_assoc]

/-- Tensor products preserve a finite ordered product of local factors. -/
theorem tensorProduct_list_prod {r : ℕ} (factors : List (Fin r → LocalMatrix)) :
    (factors.map tensorProduct).prod =
      tensorProduct (fun s => (factors.map (fun f => f s)).prod) := by
  induction factors with
  | nil => simpa using (tensorProduct_one r).symm
  | cons f fs ih =>
    simp only [List.map_cons, List.prod_cons, ih, tensorProduct_mul]

/-- One visit to each site multiplies to the actual global tensor-product matrix. -/
theorem krausWord_allSites {r : ℕ} (labels : Fin r → ColorIndex) :
    krausWord id labels = globalAdjoint labels := by
  classical
  unfold krausWord
  have h := tensorProduct_list_prod (List.ofFn (fun i : Fin r => localFactors i (labels i)))
  simp only [List.map_ofFn, Function.comp_def, tensorProduct_localAdjoint] at h
  simp only [id_eq]
  rw [h]
  have hf (s : Fin r) :
      (List.ofFn (fun i : Fin r => localFactors i (labels i) s)).prod = adjointMatrix (labels s) := by
    rw [List.ofFn_eq_map]
    rw [List.prod_map_eq_pow_single s]
    · simp [localFactors]
    · intro i hi _
      simp [localFactors, Ne.symm hi]
  simp only [hf]
  rfl

/-- A full pass visits every site once (in descending index order chronologically). -/
def localPass (r : ℕ) : StateMatrix r → StateMatrix r := scheduledPass (id : Fin r → Fin r)

theorem localPass_eq_globalChannel (r : ℕ) : localPass r = globalChannel r := by
  funext ρ
  rw [localPass, scheduledPass_expansion]
  simp only [krausWord_allSites, globalAdjoint_hermitian, globalChannel]

theorem localPass_iterate_eq (r k : ℕ) (ρ : StateMatrix r) :
    (localPass r)^[k] ρ = tensorPowerOnMatrix r k ρ := by
  rw [localPass_eq_globalChannel, tensorPowerOnMatrix_eq_globalIterate]

/-- Correlated-state mixing holds after actual sequential local passes. -/
theorem localPass_iterate_mixing (r k : ℕ) (ρ : StateMatrix r)
    (hρ : ρ.PosSemidef) (ht : Matrix.trace ρ = 1) (a b : StateConfiguration r) :
    ‖((localPass r)^[k] ρ) a b -
      (((1 : ℂ) / 8 ^ r) • (1 : StateMatrix r)) a b‖ ≤
        4 * (r : ℝ) * 320 ^ r * (1 / 2 : ℝ) ^ k := by
  rw [localPass_eq_globalChannel]
  exact globalChannel_iterate_mixing r k ρ hρ ht a b

/-- Actual local passes achieve the proved dipole-word precision cutoff. -/
theorem localPass_word_error_le_dyadic {r : ℕ} (w : List (Fin r × Fin r)) (L k : ℕ)
    (ρ : StateMatrix r) (hρ : ρ.PosSemidef) (ht : Matrix.trace ρ = 1)
    (hk : L + mixingGuard r w.length ≤ k) :
    ‖Matrix.trace (((localPass r)^[k] ρ) * wordObservable w) -
      Matrix.trace (wordObservable w) / (8 : ℂ) ^ r‖ ≤ (1 / 2 : ℝ) ^ L := by
  rw [localPass_eq_globalChannel]
  exact globalChannel_word_error_le_dyadic w L k ρ hρ ht hk

#print axioms scheduledPass_expansion
#print axioms krausWord_allSites
#print axioms localPass_eq_globalChannel
#print axioms localPass_iterate_eq
#print axioms localPass_iterate_mixing
#print axioms localPass_word_error_le_dyadic
end Color.LocalChannelPass
