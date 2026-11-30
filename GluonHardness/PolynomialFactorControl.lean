import GluonHardness.NormalizedTreeBounds
import GluonHardness.RealPolynomialUnitBounds

/-! Explicit local controls for polynomial and rational factors in normalized trees. -/
noncomputable section
namespace Color.PolynomialFactorControl
open Polynomial NormalizedTreeBounds

theorem eval_bound (P : ℝ[X]) (d : ℕ) (C : ℝ)
    (hd : P.natDegree ≤ d) (hC : 0 ≤ C) (hc : ∀ i, |P.coeff i| ≤ C)
    (t : ℝ) (ht : |t| ≤ 1) : |P.eval t| ≤ (d+1)*C := by
  have h := PolynomialUnitBounds.eval_bound (P.map Complex.ofRealHom) d C
    (natDegree_map_le.trans hd) hC (RealPolynomialUnitBounds.lift_bound P C hc)
    (t : ℂ) (by simpa using ht)
  simpa [RealPolynomialUnitBounds.lift_eval] using h

theorem eval_difference_bound (P : ℝ[X]) (d : ℕ) (C : ℝ)
    (hd : P.natDegree ≤ d) (hC : 0 ≤ C) (hc : ∀ i, |P.coeff i| ≤ C)
    (t : ℝ) (ht : |t| ≤ 1) : |P.eval t-P.eval 0| ≤ (d+1)*C*|t| := by
  have h := PolynomialUnitBounds.eval_difference_bound (P.map Complex.ofRealHom) d C
    (natDegree_map_le.trans hd) hC (RealPolynomialUnitBounds.lift_bound P C hc)
    (t : ℂ) (by simpa using ht)
  rw [show (0 : ℂ)=((0 : ℝ) : ℂ) by rfl,
    RealPolynomialUnitBounds.lift_eval,RealPolynomialUnitBounds.lift_eval] at h
  simpa only [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] using h

theorem polynomial_control (P : ℝ[X]) (d : ℕ) (C : ℝ)
    (hd : P.natDegree ≤ d) (hC : 0 ≤ C) (hc : ∀ i, |P.coeff i| ≤ C)
    (t : ℝ) (ht : |t| ≤ 1) : ScalarControl (fun x => P.eval x) t ((d+1)*C) |t| :=
  ⟨eval_bound P d C hd hC hc t ht,
    eval_bound P d C hd hC hc 0 (by norm_num),
    eval_difference_bound P d C hd hC hc t ht⟩

theorem scalar_mono {f : ℝ → ℝ} {t A B η : ℝ}
    (hf : ScalarControl f t A η) (hAB : A ≤ B) (hη : 0 ≤ η) : ScalarControl f t B η :=
  ⟨hf.value.trans hAB,hf.origin.trans hAB,
    hf.difference.trans (mul_le_mul_of_nonneg_right hAB hη)⟩

theorem scalar_mul {f g : ℝ → ℝ} {t A B η : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hη : 0 ≤ η) (hf : ScalarControl f t A η) (hg : ScalarControl g t B η) :
    ScalarControl (fun x => f x*g x) t (2*A*B) η := by
  have hab : A*B ≤ 2*A*B := by nlinarith [mul_nonneg hA hB]
  refine ⟨?_,?_,?_⟩
  · rw [abs_mul]
    exact (mul_le_mul hf.value hg.value (abs_nonneg _) hA).trans hab
  · rw [abs_mul]
    exact (mul_le_mul hf.origin hg.origin (abs_nonneg _) hA).trans hab
  · have he : f t*g t-f 0*g 0=(f t-f 0)*g t+f 0*(g t-g 0) := by ring
    rw [he]
    calc
      _ ≤ |(f t-f 0)*g t|+|f 0*(g t-g 0)| := abs_add_le _ _
      _ ≤ (A*η)*B+A*(B*η) := by
        simp only [abs_mul]
        exact add_le_add (mul_le_mul hf.difference hg.value (abs_nonneg _) (mul_nonneg hA hη))
          (mul_le_mul hf.origin hg.difference (abs_nonneg _) hA)
      _ = (2*A*B)*η := by ring

theorem inverse_polynomial_control (P : ℝ[X]) (d : ℕ) (C a : ℝ)
    (hd : P.natDegree ≤ d) (hC : 0 ≤ C) (hc : ∀ i, |P.coeff i| ≤ C)
    (ha : 0 < a) (h0 : a ≤ |P.eval 0|) (t : ℝ) (ht : |t| ≤ 1)
    (hs : (d+1)*C*|t| ≤ a/2) :
    ScalarControl (fun x => (P.eval x)⁻¹) t (2/a+(2/a)*((d+1)*C)*(1/a)) |t| := by
  have hi := RealPolynomialUnitBounds.unit_inverse_bound P d C a hd hC hc ha h0 t ht hs
  have hi0 := RealPolynomialUnitBounds.unit_inverse_bound P d C a hd hC hc ha h0 0
    (by norm_num) (by simp; positivity)
  have he := RealPolynomialUnitBounds.unit_inverse_difference_bound P d C a hd hC hc ha h0 t ht hs
  have hD : 0 ≤ (2/a)*((d+1)*C)*(1/a) := by positivity
  refine ⟨by linarith,by linarith,?_⟩
  calc
    _ ≤ ((2/a)*((d+1)*C)*(1/a))*|t| := by convert he using 1; ring
    _ ≤ (2/a+(2/a)*((d+1)*C)*(1/a))*|t| :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (abs_nonneg t)

#print axioms polynomial_control
#print axioms inverse_polynomial_control
#print axioms scalar_mul
end Color.PolynomialFactorControl
