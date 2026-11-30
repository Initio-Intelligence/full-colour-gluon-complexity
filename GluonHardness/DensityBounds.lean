import Mathlib.Analysis.Matrix.Order
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith

namespace Color
open scoped Matrix MatrixOrder ComplexOrder

/-- Every entry of an arbitrary correlated, positive trace-one complex matrix
has modulus at most one. No product-state assumption occurs. -/
theorem density_entry_bound {ι : Type*} [Fintype ι] (ρ : Matrix (ι) (ι) ℂ)
    (hρ : ρ.PosSemidef) (ht : Matrix.trace ρ = 1) (i j : ι) : ‖ρ i j‖ ≤ 1 := by
  classical
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hρ.nonneg
  have hd : ∀ i, (ρ i i).re = ∑ k : ι, ‖B k i‖^2 := by
    intro i
    rw [hB]
    simp only [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum]
    apply Finset.sum_congr rfl
    intro k _
    simp [Complex.mul_re, Complex.sq_norm, Complex.normSq_apply]
  have htotal : (∑ i : ι, ∑ k : ι, ‖B k i‖^2) = 1 := by
    have h := congrArg Complex.re ht
    simp only [Matrix.trace, Matrix.diag, Complex.re_sum, Complex.one_re, hd] at h
    exact h
  have hc : ∀ i, (∑ k : ι, ‖B k i‖^2) ≤ 1 := by
    intro i
    rw [← htotal]
    exact Finset.single_le_sum (f := fun j => ∑ k : ι, ‖B k j‖^2)
      (fun j _ => Finset.sum_nonneg (fun k _ => sq_nonneg _))
      (Finset.mem_univ i)
  rw [hB, Matrix.star_eq_conjTranspose, Matrix.mul_apply]
  calc
    _ ≤ ∑ k : ι, ‖star (B k i) * B k j‖ := norm_sum_le _ _
    _ ≤ ∑ k : ι, (‖B k i‖^2 + ‖B k j‖^2)/2 := by
      apply Finset.sum_le_sum
      intro k _
      rw [norm_mul, norm_star]
      nlinarith [sq_nonneg (‖B k i‖ - ‖B k j‖)]
    _ = ((∑ k : ι, ‖B k i‖^2) + (∑ k : ι, ‖B k j‖^2))/2 := by
      rw [← Finset.sum_div, Finset.sum_add_distrib]
    _ ≤ 1 := by linarith [hc i, hc j]

#print axioms density_entry_bound
end Color
