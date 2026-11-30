import GluonHardness.PolynomialUnitBounds

/-! Real specialization of the previously checked complex polynomial-unit estimates. -/
noncomputable section
namespace RealPolynomialUnitBounds
open Polynomial

theorem lift_eval (P : ℝ[X]) (t : ℝ) :
    (P.map Complex.ofRealHom).eval (t : ℂ) = ((P.eval t : ℝ) : ℂ) := by
  rw [eval_map]
  exact eval₂_at_apply Complex.ofRealHom t

theorem lift_bound (P : ℝ[X]) (C : ℝ) (hc : ∀ i, |P.coeff i| ≤ C) :
    ∀ i, ‖(P.map Complex.ofRealHom).coeff i‖ ≤ C := by
  intro i
  simpa using hc i

theorem unit_lower_bound (P : ℝ[X]) (d : ℕ) (C a : ℝ)
    (hd : P.natDegree ≤ d) (hC : 0 ≤ C) (hc : ∀ i, |P.coeff i| ≤ C)
    (h0 : a ≤ |P.eval 0|) (t : ℝ) (ht : |t| ≤ 1)
    (hsmall : (d+1)*C*|t| ≤ a/2) : a/2 ≤ |P.eval t| := by
  have h := PolynomialUnitBounds.unit_lower_bound (P.map Complex.ofRealHom) d C a
    (natDegree_map_le.trans hd) hC (lift_bound P C hc)
    (by simpa [lift_eval] using h0) (t : ℂ) (by simpa using ht) (by simpa using hsmall)
  simpa [lift_eval] using h

theorem unit_inverse_bound (P : ℝ[X]) (d : ℕ) (C a : ℝ)
    (hd : P.natDegree ≤ d) (hC : 0 ≤ C) (hc : ∀ i, |P.coeff i| ≤ C)
    (ha : 0 < a) (h0 : a ≤ |P.eval 0|) (t : ℝ) (ht : |t| ≤ 1)
    (hsmall : (d+1)*C*|t| ≤ a/2) : |(P.eval t)⁻¹| ≤ 2/a := by
  have h := PolynomialUnitBounds.unit_inverse_bound (P.map Complex.ofRealHom) d C a
    (natDegree_map_le.trans hd) hC (lift_bound P C hc) ha
    (by simpa [lift_eval] using h0) (t : ℂ) (by simpa using ht) (by simpa using hsmall)
  simpa [lift_eval] using h

theorem unit_inverse_difference_bound (P : ℝ[X]) (d : ℕ) (C a : ℝ)
    (hd : P.natDegree ≤ d) (hC : 0 ≤ C) (hc : ∀ i, |P.coeff i| ≤ C)
    (ha : 0 < a) (h0 : a ≤ |P.eval 0|) (t : ℝ) (ht : |t| ≤ 1)
    (hsmall : (d+1)*C*|t| ≤ a/2) :
    |(P.eval t)⁻¹-(P.eval 0)⁻¹| ≤ (2/a)*((d+1)*C*|t|)*(1/a) := by
  have h := PolynomialUnitBounds.unit_inverse_difference_bound (P.map Complex.ofRealHom) d C a
    (natDegree_map_le.trans hd) hC (lift_bound P C hc) ha
    (by simpa [lift_eval] using h0) (t : ℂ) (by simpa using ht) (by simpa using hsmall)
  rw [show (0 : ℂ) = ((0 : ℝ) : ℂ) by rfl,lift_eval,lift_eval] at h
  simpa only [← Complex.ofReal_inv,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] using h

#print axioms unit_lower_bound
#print axioms unit_inverse_bound
#print axioms unit_inverse_difference_bound
end RealPolynomialUnitBounds
