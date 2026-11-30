import GluonHardness.DipoleWordBounds

/-! Explicit tensor-product matrix algebra in the actual configuration basis. -/
noncomputable section
namespace Color.ThreeLayerTrace
open scoped BigOperators
open DipoleWordBounds DepolarizationMixing AdjointColor

abbrev LocalMatrix := Matrix ColorIndex ColorIndex ℂ

/-- Tensor product in the actual full configuration basis used by dipoleMap. -/
def tensorProduct {r : ℕ} (M : Fin r → LocalMatrix) : StateMatrix r :=
  fun x y => ∏ s : Fin r, M s (x s) (y s)

theorem tensorProduct_mul {r : ℕ} (M N : Fin r → LocalMatrix) :
    tensorProduct M * tensorProduct N = tensorProduct (fun s => M s * N s) := by
  ext x y
  simp only [tensorProduct, Matrix.mul_apply]
  simp_rw [← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun (s : Fin r) (z : ColorIndex) =>
    M s (x s) z * N s z (y s))).symm

/-- Trace factorization is a proved finite sum/product identity. -/
theorem tensorProduct_trace {r : ℕ} (M : Fin r → LocalMatrix) :
    Matrix.trace (tensorProduct M) = ∏ s : Fin r, Matrix.trace (M s) := by
  simp only [Matrix.trace, Matrix.diag_apply, tensorProduct]
  exact (Fintype.prod_sum (fun (s : Fin r) (z : ColorIndex) => M s z z)).symm

theorem tensorProduct_one (r : ℕ) :
    tensorProduct (fun _ : Fin r => (1 : LocalMatrix)) = 1 := by
  classical
  ext x y
  by_cases hxy : x = y
  · subst y
    simp [tensorProduct]
  · obtain ⟨s,hs⟩ : ∃ s : Fin r, x s ≠ y s := by
      by_contra h
      push_neg at h
      exact hxy (funext h)
    simp only [tensorProduct, Matrix.one_apply, if_neg hxy]
    exact Finset.prod_eq_zero (Finset.mem_univ s) (if_neg hs)

/-- One actual adjoint matrix at a site and identity at the remaining sites. -/
def localFactors {r : ℕ} (i : Fin r) (a : ColorIndex) : Fin r → LocalMatrix :=
  fun s => if s = i then adjointMatrix a else 1

theorem tensorProduct_localAdjoint {r : ℕ} (i : Fin r) (a : ColorIndex) :
    tensorProduct (localFactors i a) = localAdjoint i a := by
  classical
  ext x y
  by_cases h : ∀ s : Fin r, s ≠ i → x s = y s
  · have ht (s : Fin r) : localFactors i a s (x s) (y s) =
        if s = i then adjointMatrix a (x i) (y i) else 1 := by
      by_cases hs : s = i
      · subst s
        simp [localFactors]
      · simp [localFactors, hs, Matrix.one_apply, h s hs]
    simp only [tensorProduct, localAdjoint, if_pos h]
    simp_rw [ht]
    simp
  · obtain ⟨s,hs,hxy⟩ : ∃ s : Fin r, s ≠ i ∧ x s ≠ y s := by
      push_neg at h
      exact h
    simp only [tensorProduct, localAdjoint, if_neg h]
    apply Finset.prod_eq_zero (Finset.mem_univ s)
    simp [localFactors, hs, hxy]

#print axioms tensorProduct_mul
#print axioms tensorProduct_trace
#print axioms tensorProduct_one
#print axioms tensorProduct_localAdjoint
end Color.ThreeLayerTrace
