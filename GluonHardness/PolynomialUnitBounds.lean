import GluonHardness.CurrentPrecision

/-! Elementary quantitative control of polynomial units near zero. -/
noncomputable section
namespace PolynomialUnitBounds
open Polynomial
open scoped BigOperators

theorem eval_difference_bound (P : ℂ[X]) (d : ℕ) (C : ℝ)
    (hd : P.natDegree ≤ d) (hC : 0 ≤ C) (hc : ∀ i, ‖P.coeff i‖ ≤ C)
    (u : ℂ) (hu : ‖u‖ ≤ 1) :
    ‖P.eval u-P.eval 0‖ ≤ (d+1)*C*‖u‖ := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hd) u,
    eval_eq_sum_range' (Nat.lt_succ_of_le hd) 0, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ Finset.range (d+1), ‖P.coeff i*u^i-P.coeff i*(0 : ℂ)^i‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ Finset.range (d+1), C*‖u‖ := by
      apply Finset.sum_le_sum
      intro i hi
      by_cases hz : i = 0
      · subst i
        simp only [pow_zero, sub_self, norm_zero]
        exact mul_nonneg hC (norm_nonneg u)
      · rw [zero_pow hz, mul_zero, sub_zero, norm_mul, norm_pow]
        have hp : ‖u‖^i ≤ ‖u‖ := by
          simpa using pow_le_pow_of_le_one (norm_nonneg u) hu (show 1 ≤ i by omega)
        exact mul_le_mul (hc i) hp (by positivity) hC
    _ = (d+1)*C*‖u‖ := by simp [Nat.cast_add, Nat.cast_one, mul_assoc]

theorem eval_bound (P : ℂ[X]) (d : ℕ) (C : ℝ)
    (hd : P.natDegree ≤ d) (hC : 0 ≤ C) (hc : ∀ i, ‖P.coeff i‖ ≤ C)
    (u : ℂ) (hu : ‖u‖ ≤ 1) : ‖P.eval u‖ ≤ (d+1)*C := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hd) u]
  calc
    _ ≤ ∑ i ∈ Finset.range (d+1), ‖P.coeff i*u^i‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ Finset.range (d+1), C*1 := by
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_mul, norm_pow]
      exact mul_le_mul (hc i) (pow_le_one₀ (norm_nonneg u) hu) (by positivity) hC
    _ = (d+1)*C := by simp [Nat.cast_add, Nat.cast_one]

theorem unit_lower_bound (P : ℂ[X]) (d : ℕ) (C a : ℝ)
    (hd : P.natDegree ≤ d) (hC : 0 ≤ C) (hc : ∀ i, ‖P.coeff i‖ ≤ C)
    (h0 : a ≤ ‖P.eval 0‖) (u : ℂ) (hu : ‖u‖ ≤ 1)
    (hsmall : (d+1)*C*‖u‖ ≤ a/2) : a/2 ≤ ‖P.eval u‖ := by
  have he := eval_difference_bound P d C hd hC hc u hu
  have ht := norm_sub_norm_le (P.eval 0) (P.eval u)
  rw [norm_sub_rev] at ht
  linarith

theorem unit_inverse_bound (P : ℂ[X]) (d : ℕ) (C a : ℝ)
    (hd : P.natDegree ≤ d) (hC : 0 ≤ C) (hc : ∀ i, ‖P.coeff i‖ ≤ C)
    (ha : 0 < a) (h0 : a ≤ ‖P.eval 0‖) (u : ℂ) (hu : ‖u‖ ≤ 1)
    (hsmall : (d+1)*C*‖u‖ ≤ a/2) : ‖(P.eval u)⁻¹‖ ≤ 2/a := by
  have hl := unit_lower_bound P d C a hd hC hc h0 u hu hsmall
  calc
    _ = 1/‖P.eval u‖ := by rw [norm_inv, one_div]
    _ ≤ 1/(a/2) := one_div_le_one_div_of_le (by positivity) hl
    _ = 2/a := by ring

theorem inverse_difference_bound (x y : ℂ) (hx : x ≠ 0) (hy : y ≠ 0)
    (A B E : ℝ) (hA : 0 ≤ A) (_hB : 0 ≤ B) (hE : 0 ≤ E)
    (hxi : ‖x⁻¹‖ ≤ A) (hyi : ‖y⁻¹‖ ≤ B) (hd : ‖x-y‖ ≤ E) :
    ‖x⁻¹-y⁻¹‖ ≤ A*E*B := by
  have he : x⁻¹-y⁻¹ = x⁻¹*(y-x)*y⁻¹ := by field_simp
  rw [he, norm_mul, norm_mul, norm_sub_rev]
  exact mul_le_mul (mul_le_mul hxi hd (norm_nonneg _) hA) hyi (norm_nonneg _) (mul_nonneg hA hE)

theorem unit_inverse_difference_bound (P : ℂ[X]) (d : ℕ) (C a : ℝ)
    (hd : P.natDegree ≤ d) (hC : 0 ≤ C) (hc : ∀ i, ‖P.coeff i‖ ≤ C)
    (ha : 0 < a) (h0 : a ≤ ‖P.eval 0‖) (u : ℂ) (hu : ‖u‖ ≤ 1)
    (hsmall : (d+1)*C*‖u‖ ≤ a/2) :
    ‖(P.eval u)⁻¹-(P.eval 0)⁻¹‖ ≤ (2/a)*((d+1)*C*‖u‖)*(1/a) := by
  have hl := unit_lower_bound P d C a hd hC hc h0 u hu hsmall
  have hn : P.eval u ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity : 0 < a/2) hl)
  have hn0 : P.eval 0 ≠ 0 := norm_pos_iff.mp (ha.trans_le h0)
  have hb : ‖(P.eval 0)⁻¹‖ ≤ 1/a := by
    rw [norm_inv, ← one_div]
    exact one_div_le_one_div_of_le ha h0
  exact inverse_difference_bound _ _ hn hn0 _ _ _ (by positivity) (by positivity)
    (by positivity) (unit_inverse_bound P d C a hd hC hc ha h0 u hu hsmall) hb
    (eval_difference_bound P d C hd hC hc u hu)

#print axioms eval_difference_bound
#print axioms eval_bound
#print axioms unit_lower_bound
#print axioms unit_inverse_bound
#print axioms unit_inverse_difference_bound
end PolynomialUnitBounds
