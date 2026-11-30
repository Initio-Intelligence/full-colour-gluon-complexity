import GluonHardness.Histogram
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.Ring

namespace Color

variable {K : Type*} [Field K]

/-- The values at powers 1,...,n determine the coefficients when all bases
are distinct and nonzero. This is algebraic uniqueness, not a bit-cost theorem. -/
theorem coefficients_unique_from_positive_powers {n : ℕ}
    (f c d : Fin n → K) (hf : Function.Injective f) (hn : ∀ j, f j ≠ 0)
    (h : ∀ i : Fin n,
      (∑ j : Fin n, c j * f j ^ ((i : ℕ) + 1)) =
      (∑ j : Fin n, d j * f j ^ ((i : ℕ) + 1))) : c = d := by
  have hz : (fun j => (c j - d j) * f j) = (0 : Fin n → K) := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hf
    intro i
    calc
      (∑ j : Fin n, ((c j - d j) * f j) * f j ^ (i : ℕ)) =
          (∑ j : Fin n, c j * f j ^ ((i : ℕ) + 1)) -
          (∑ j : Fin n, d j * f j ^ ((i : ℕ) + 1)) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro j _
        rw [pow_succ]
        ring
      _ = 0 := sub_eq_zero.mpr (h i)
  funext j
  have hj : (c j - d j) * f j = 0 := congrFun hz j
  exact sub_eq_zero.mp ((mul_eq_zero.mp hj).resolve_right (hn j))

/-- Applying the preceding theorem to the actual five eigenvalue products. -/
theorem histogram_coefficients_unique [CharZero K] {n m : ℕ}
    (hist : Fin n → Histogram) (hi : Function.Injective hist)
    (ht : ∀ j, (hist j).total = m) (c d : Fin n → K)
    (h : ∀ i : Fin n,
      (∑ j : Fin n, c j * ((hist j).product : K) ^ ((i : ℕ) + 1)) =
      (∑ j : Fin n, d j * ((hist j).product : K) ^ ((i : ℕ) + 1))) : c = d := by
  apply coefficients_unique_from_positive_powers
    (fun j => ((hist j).product : K)) c d
  · intro i j hij
    apply hi
    apply Histogram.eq_of_total_eq_of_product_eq ((ht i).trans (ht j).symm)
    have hij' : ((hist i).product : K) = ((hist j).product : K) := hij
    exact_mod_cast hij'
  · intro j
    exact_mod_cast Histogram.product_ne_zero (hist j)
  · exact h

#print axioms coefficients_unique_from_positive_powers
#print axioms histogram_coefficients_unique
end Color
