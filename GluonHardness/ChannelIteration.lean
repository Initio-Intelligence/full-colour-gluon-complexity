import GluonHardness.DipoleWordBounds

/-!
# Actual tensor-channel iteration

Finite product-of-sums identities identify the product of local matrix
powers with iterates of the one-step tensor channel. The one-step map is
then identified with explicit tensor-product adjoint conjugations.
-/

namespace Color.ChannelIteration

open GadgetPowers Depolarization DepolarizationMixing DipoleWordBounds
open scoped Matrix MatrixOrder ComplexOrder

noncomputable def kernelMatrix (r k : ℕ) : Matrix (Configuration r) (Configuration r) ℝ :=
  tensorPowerKernel r k

theorem kernelMatrix_zero (r : ℕ) : kernelMatrix r 0 = 1 := by
  classical
  ext x y
  change (∏ s : Fin r, (phiMatrix ^ 0) (x s) (y s)) = _
  simp only [pow_zero, Matrix.one_apply]
  by_cases h : x = y
  · subst y
    simp
  · rw [if_neg h]
    have hex : ∃ s, x s ≠ y s := by
      by_contra hn
      push_neg at hn
      exact h (funext hn)
    obtain ⟨s, hs⟩ := hex
    apply Finset.prod_eq_zero (Finset.mem_univ s)
    simp [hs]

/-- Product-of-sums expansion proves the actual tensor kernel multiplication law. -/
theorem kernelMatrix_succ (r k : ℕ) :
    kernelMatrix r (k + 1) = kernelMatrix r 1 * kernelMatrix r k := by
  classical
  ext x y
  change (∏ s : Fin r, (phiMatrix ^ (k + 1)) (x s) (y s)) =
    ∑ z : Configuration r,
      (∏ s : Fin r, (phiMatrix ^ 1) (x s) (z s)) *
        (∏ s : Fin r, (phiMatrix ^ k) (z s) (y s))
  rw [pow_succ' phiMatrix k]
  simp only [pow_one, Matrix.mul_apply]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro z hz
  rw [Finset.prod_mul_distrib]

theorem kernelMatrix_eq_power (r k : ℕ) : kernelMatrix r k = kernelMatrix r 1 ^ k := by
  induction k with
  | zero => simp [kernelMatrix_zero]
  | succ k ih => rw [kernelMatrix_succ, ih, pow_succ']

noncomputable def complexKernelMatrix (r k : ℕ) :
    Matrix (Configuration r) (Configuration r) ℂ :=
  Complex.ofRealHom.mapMatrix (kernelMatrix r k)

theorem complexKernelMatrix_zero (r : ℕ) : complexKernelMatrix r 0 = 1 := by
  simp [complexKernelMatrix, kernelMatrix_zero]

theorem complexKernelMatrix_succ (r k : ℕ) :
    complexKernelMatrix r (k + 1) = complexKernelMatrix r 1 * complexKernelMatrix r k := by
  unfold complexKernelMatrix
  rw [kernelMatrix_succ r k, map_mul]

theorem tensorPowerAction_eq_mulVec (r k : ℕ) (v : Configuration r → ℂ) :
    tensorPowerAction r k v = complexKernelMatrix r k *ᵥ v := rfl

theorem tensorPowerAction_zero (r : ℕ) (v : Configuration r → ℂ) :
    tensorPowerAction r 0 v = v := by
  rw [tensorPowerAction_eq_mulVec, complexKernelMatrix_zero, Matrix.one_mulVec]

theorem tensorPowerAction_succ (r k : ℕ) (v : Configuration r → ℂ) :
    tensorPowerAction r (k + 1) v = tensorPowerAction r 1 (tensorPowerAction r k v) := by
  simp only [tensorPowerAction_eq_mulVec]
  rw [complexKernelMatrix_succ r k, Matrix.mulVec_mulVec]

theorem vectorize_injective (r : ℕ) : Function.Injective (vectorize (r := r)) := by
  intro A B h
  ext a b
  exact congrFun h (pairConfiguration a b)

theorem vectorize_tensorPowerOnMatrix (r k : ℕ) (ρ : StateMatrix r) :
    vectorize (tensorPowerOnMatrix r k ρ) = tensorPowerAction r k (vectorize ρ) := rfl

theorem tensorPowerOnMatrix_zero (r : ℕ) (ρ : StateMatrix r) :
    tensorPowerOnMatrix r 0 ρ = ρ := by
  apply vectorize_injective r
  rw [vectorize_tensorPowerOnMatrix, tensorPowerAction_zero]

theorem tensorPowerOnMatrix_succ (r k : ℕ) (ρ : StateMatrix r) :
    tensorPowerOnMatrix r (k + 1) ρ = tensorPowerOnMatrix r 1 (tensorPowerOnMatrix r k ρ) := by
  apply vectorize_injective r
  simp only [vectorize_tensorPowerOnMatrix]
  exact tensorPowerAction_succ r k (vectorize ρ)

/-- The existing kernel-power action is the functional iterate of its actual one-step map. -/
theorem tensorPowerOnMatrix_eq_iterate (r k : ℕ) (ρ : StateMatrix r) :
    tensorPowerOnMatrix r k ρ = (tensorPowerOnMatrix r 1)^[k] ρ := by
  induction k with
  | zero => exact tensorPowerOnMatrix_zero r ρ
  | succ k ih => rw [tensorPowerOnMatrix_succ, ih, Function.iterate_succ_apply']

/-- Explicit tensor products of the actual adjoint matrices, one label per site. -/
noncomputable def globalAdjoint {r : ℕ} (labels : Fin r → ColorIndex) : StateMatrix r :=
  fun x y => ∏ s : Fin r, AdjointColor.adjointMatrix (labels s) (x s) (y s)

theorem globalAdjoint_hermitian {r : ℕ} (labels : Fin r → ColorIndex) :
    (globalAdjoint labels).conjTranspose = globalAdjoint labels := by
  ext x y
  simp only [globalAdjoint, Matrix.conjTranspose_apply, star_prod,
    AdjointColor.adjoint_hermitian]

/-- The actual global adjoint-conjugation map, normalized once per site. -/
noncomputable def globalChannel (r : ℕ) (ρ : StateMatrix r) : StateMatrix r :=
  (1 / (3 : ℂ) ^ r) • ∑ labels : Fin r → ColorIndex,
    globalAdjoint labels * ρ * globalAdjoint labels

theorem globalChannel_eq_conjugation (r : ℕ) (ρ : StateMatrix r) :
    globalChannel r ρ = (1 / (3 : ℂ) ^ r) • ∑ labels : Fin r → ColorIndex,
      globalAdjoint labels * ρ * (globalAdjoint labels).conjTranspose := by
  simp only [globalAdjoint_hermitian, globalChannel]

/-- The actual global conjugation kernel factors into the proved local kernels. -/
theorem global_adjoint_kernel (r : ℕ) (a b c d : StateConfiguration r) :
    (∑ labels : Fin r → ColorIndex,
      globalAdjoint labels a c * globalAdjoint labels d b) / (3 : ℂ) ^ r =
        (tensorPowerKernel r 1 (pairConfiguration a b) (pairConfiguration c d) : ℂ) := by
  unfold globalAdjoint
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (s : Fin r) (e : ColorIndex) =>
    AdjointColor.adjointMatrix e (a s) (c s) * AdjointColor.adjointMatrix e (d s) (b s))]
  rw [show (3 : ℂ) ^ r = ∏ _s : Fin r, (3 : ℂ) by simp,
    ← Finset.prod_div_distrib]
  simp_rw [adjoint_kernel]
  simp [tensorPowerKernel, phiMatrix, tensorMatrix, pairConfiguration]

/-- Matrix-index form of the configuration-vector kernel action. -/
theorem tensorPowerOnMatrix_entry (r k : ℕ) (ρ : StateMatrix r)
    (a b : StateConfiguration r) :
    tensorPowerOnMatrix r k ρ a b =
      ∑ c : StateConfiguration r, ∑ d : StateConfiguration r,
        (tensorPowerKernel r k (pairConfiguration a b) (pairConfiguration c d) : ℂ) *
          ρ c d := by
  let e : Configuration r ≃ StateConfiguration r × StateConfiguration r :=
    Equiv.arrowProdEquivProdArrow (Fin r) (fun _ => Fin 8) (fun _ => Fin 8)
  have hr : tensorPowerOnMatrix r k ρ a b =
      ∑ cd : StateConfiguration r × StateConfiguration r,
        (tensorPowerKernel r k (pairConfiguration a b)
          (pairConfiguration cd.1 cd.2) : ℂ) * ρ cd.1 cd.2 := by
    exact (e.symm.sum_comp (fun y =>
      (tensorPowerKernel r k (pairConfiguration a b) y : ℂ) * vectorize ρ y)).symm
  simpa only [Fintype.sum_prod_type] using hr

/-- The explicit global adjoint-conjugation map equals the one-step tensor kernel. -/
theorem globalChannel_eq_tensorPowerOne (r : ℕ) :
    globalChannel r = tensorPowerOnMatrix r 1 := by
  funext ρ
  ext a b
  calc
    globalChannel r ρ a b =
        ∑ labels : Fin r → ColorIndex, ∑ c : StateConfiguration r, ∑ d : StateConfiguration r,
          (globalAdjoint labels a c * globalAdjoint labels d b / (3 : ℂ) ^ r) * ρ c d := by
      simp only [globalChannel, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply,
        Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro labels hl
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro c hc
      apply Finset.sum_congr rfl
      intro d hd
      ring
    _ = ∑ c : StateConfiguration r, ∑ d : StateConfiguration r,
        (∑ labels : Fin r → ColorIndex,
          globalAdjoint labels a c * globalAdjoint labels d b / (3 : ℂ) ^ r) * ρ c d := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro c hc
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro d hd
      rw [Finset.sum_mul]
    _ = ∑ c : StateConfiguration r, ∑ d : StateConfiguration r,
        (tensorPowerKernel r 1 (pairConfiguration a b) (pairConfiguration c d) : ℂ) *
          ρ c d := by
      simp only [← Finset.sum_div, global_adjoint_kernel]
    _ = tensorPowerOnMatrix r 1 ρ a b := (tensorPowerOnMatrix_entry r 1 ρ a b).symm

/-- Kernel powers are actual functional iterates of the explicit global adjoint channel. -/
theorem tensorPowerOnMatrix_eq_globalIterate (r k : ℕ) (ρ : StateMatrix r) :
    tensorPowerOnMatrix r k ρ = (globalChannel r)^[k] ρ := by
  rw [globalChannel_eq_tensorPowerOne]
  exact tensorPowerOnMatrix_eq_iterate r k ρ

/-- The correlated-state mixing estimate now applies to actual channel iterates. -/
theorem globalChannel_iterate_mixing (r k : ℕ) (ρ : StateMatrix r)
    (hρ : ρ.PosSemidef) (ht : Matrix.trace ρ = 1) (a b : StateConfiguration r) :
    ‖((globalChannel r)^[k] ρ) a b -
      (((1 : ℂ) / 8 ^ r) • (1 : StateMatrix r)) a b‖ ≤
        4 * (r : ℝ) * 320 ^ r * (1 / 2 : ℝ) ^ k := by
  have h := correlated_density_mixing r k ρ hρ ht a b
  rw [tensorPowerOnMatrix_eq_globalIterate] at h
  exact h

/-- The dyadic dipole-word guarantee concerns actual repeated global channels. -/
theorem globalChannel_word_error_le_dyadic {r : ℕ} (w : List (Fin r × Fin r)) (L k : ℕ)
    (ρ : StateMatrix r) (hρ : ρ.PosSemidef) (ht : Matrix.trace ρ = 1)
    (hk : L + mixingGuard r w.length ≤ k) :
    ‖Matrix.trace (((globalChannel r)^[k] ρ) * wordObservable w) -
      Matrix.trace (wordObservable w) / (8 : ℂ) ^ r‖ ≤ (1 / 2 : ℝ) ^ L := by
  have h := mixed_word_error_le_dyadic w L k ρ hρ ht hk
  rw [tensorPowerOnMatrix_eq_globalIterate] at h
  exact h

#print axioms kernelMatrix_succ
#print axioms kernelMatrix_eq_power
#print axioms tensorPowerOnMatrix_eq_iterate
#print axioms global_adjoint_kernel
#print axioms globalChannel_eq_tensorPowerOne
#print axioms tensorPowerOnMatrix_eq_globalIterate
#print axioms globalChannel_word_error_le_dyadic

end Color.ChannelIteration
