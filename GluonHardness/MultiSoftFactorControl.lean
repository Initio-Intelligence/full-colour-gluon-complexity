import GluonHardness.PolynomialFactorControl
import GluonHardness.MultiSoftUnitBounds

/-! Quantitative controls for literal cleared recoil and channel factors. -/
noncomputable section
namespace Color.MultiSoftFactorControl
open FourGluonSeed Polynomial MultiSoftPolynomial MultiSoftCoefficientBound
open MultiSoftUnitBounds NormalizedTreeBounds PolynomialFactorControl

def recoilScale (m : ℕ) (A : ℝ) : ℝ := (m+1)*rBound m A
def inverseRecoilScale (m : ℕ) (A : ℝ) : ℝ := 1/2+recoilScale m A/8
def inverseChannelScale (m : ℕ) (A : ℝ) : ℝ := 512+131072*variationScale m A
def momentumScale (m : ℕ) (A : ℝ) : ℝ :=
  2*((2*m+1)*momentumBound m A)*inverseRecoilScale m A
def propagatorScale (m : ℕ) (A : ℝ) : ℝ :=
  4*(recoilScale m A)^2*inverseChannelScale m A

theorem recoil_control {m : ℕ} (q : Fin m → R4) (A : ℝ)
    (hq : ∀ i μ, |q i μ| ≤ A) (t : ℝ) (ht : |t| ≤ 1) :
    ScalarControl (fun x => (recoilPoly q).eval x) t (recoilScale m A) |t| := by
  exact polynomial_control _ m _ (recoilPoly_degree q)
    (recoilPoly_bound q A hq).nonneg (recoilPoly_bound q A hq) t ht

theorem inverse_recoil_control {m : ℕ} (q : Fin m → R4) (A : ℝ)
    (hq : ∀ i μ, |q i μ| ≤ A) (t : ℝ) (ht : |t| ≤ 1)
    (hs : recoilScale m A*|t| ≤ 2) :
    ScalarControl (fun x => ((recoilPoly q).eval x)⁻¹) t (inverseRecoilScale m A) |t| := by
  have h := inverse_polynomial_control (recoilPoly q) m (rBound m A) 4
    (recoilPoly_degree q) (recoilPoly_bound q A hq).nonneg (recoilPoly_bound q A hq)
    (by norm_num) (by rw [recoilPoly_zero]; norm_num) t ht (by norm_num [recoilScale] at hs ⊢; exact hs)
  convert h using 1 <;> simp only [inverseRecoilScale,recoilScale] <;> ring

theorem inverse_channel_control {m : ℕ} (q : Fin m → R4) (A : ℝ) (hA : 0 ≤ A)
    (hq : ∀ i μ, |q i μ| ≤ A) (hqi : ∀ i μ, ∃ z : ℤ, (4 : ℝ)*q i μ=(z : ℝ))
    (S : Finset (Fin 4 ⊕ Fin m)) (U : ℝ[X]) (d : ℕ)
    (h : channelNumerator q S=Polynomial.X^d*U) (h0 : U.eval 0 ≠ 0)
    (t : ℝ) (ht : |t| ≤ 1) (hs : variationScale m A*|t| ≤ 1/512) :
    ScalarControl (fun x => (U.eval x)⁻¹) t (inverseChannelScale m A) |t| := by
  have hb := channel_unit_bounds q A hA hq hqi S U d h h0 t ht hs
  have hb0 := channel_unit_bounds q A hA hq hqi S U d h h0 0 (by norm_num) (by norm_num)
  have hC := (channel_unit_coeff q A hA hq S U d h 0)
  have hCn : 0 ≤ channelBound m A := (abs_nonneg _).trans hC
  have hV : 0 ≤ variationScale m A := by unfold variationScale; positivity
  refine ⟨hb.2.1.trans ?_,hb0.2.1.trans ?_,hb.2.2.trans ?_⟩
  · unfold inverseChannelScale; linarith
  · unfold inverseChannelScale; linarith
  · exact mul_le_mul_of_nonneg_right (by unfold inverseChannelScale; linarith) (abs_nonneg t)

theorem momentum_control {m : ℕ} (q : Fin m → R4) (A : ℝ) (hA : 0 ≤ A)
    (hq : ∀ i μ, |q i μ| ≤ A) (t : ℝ) (ht : |t| ≤ 1)
    (hs : recoilScale m A*|t| ≤ 2) (i : Fin 4 ⊕ Fin m) :
    VectorControl (fun x => MultiSoftRecoil.momenta q (diagonalEnergy x) i) t (momentumScale m A) |t| := by
  have hr := inverse_recoil_control q A hq t ht hs
  have hn (μ : Fin 4) := polynomial_control (momentumNumerator q i μ) (2*m) (momentumBound m A)
    (momentumNumerator_degree q i μ) (momentumNumerator_bound q A hA hq i μ).nonneg
    (momentumNumerator_bound q A hA hq i μ) t ht
  have hRn : 0 ≤ inverseRecoilScale m A := (abs_nonneg _).trans hr.value
  have hNn : 0 ≤ ((2*m : ℕ)+1 : ℝ)*momentumBound m A := (abs_nonneg _).trans (hn 0).value
  have hm (μ : Fin 4) := scalar_mul hNn hRn (abs_nonneg t) (hn μ) hr
  have hRt : (recoilPoly q).eval t ≠ 0 := by
    have hl := RealPolynomialUnitBounds.unit_lower_bound (recoilPoly q) m (rBound m A) 4
      (recoilPoly_degree q) (recoilPoly_bound q A hq).nonneg (recoilPoly_bound q A hq)
      (by rw [recoilPoly_zero]; norm_num) t ht (by norm_num [recoilScale] at hs ⊢; exact hs)
    intro he
    rw [he,abs_zero] at hl
    norm_num at hl
  have he (x : ℝ) (hx : (recoilPoly q).eval x ≠ 0) (μ : Fin 4) :
      (momentumNumerator q i μ).eval x*((recoilPoly q).eval x)⁻¹=
      MultiSoftRecoil.momenta q (diagonalEnergy x) i μ := by
    have hd : dot (MultiSoftRecoil.totalOutgoing q (diagonalEnergy x)) MultiSoftRecoil.ell ≠ 0 := by
      intro hd
      apply hx
      rw [recoilPoly_eval,hd,mul_zero]
    rw [momentumNumerator_eval q x hd]
    field_simp
  have hz : (recoilPoly q).eval 0 ≠ 0 := by rw [recoilPoly_zero]; norm_num
  refine ⟨?_,?_,?_⟩ <;> intro μ
  · simpa only [he t hRt μ,momentumScale,Nat.cast_mul,Nat.cast_ofNat] using (hm μ).value
  · simpa only [he 0 hz μ,momentumScale,Nat.cast_mul,Nat.cast_ofNat] using (hm μ).origin
  · simpa only [he t hRt μ,he 0 hz μ,momentumScale,Nat.cast_mul,Nat.cast_ofNat,Pi.sub_apply]
      using (hm μ).difference

theorem propagator_control {m : ℕ} (q : Fin m → R4) (A : ℝ) (hA : 0 ≤ A)
    (hq : ∀ i μ, |q i μ| ≤ A) (hqi : ∀ i μ, ∃ z : ℤ, (4 : ℝ)*q i μ=(z : ℝ))
    (S : Finset (Fin 4 ⊕ Fin m)) (U : ℝ[X]) (d : ℕ)
    (h : channelNumerator q S=Polynomial.X^d*U) (h0 : U.eval 0 ≠ 0)
    (t : ℝ) (ht : |t| ≤ 1) (hs : variationScale m A*|t| ≤ 1/512) :
    ScalarControl (fun x => ((recoilPoly q).eval x)^2*(U.eval x)⁻¹)
      t (propagatorScale m A) |t| := by
  have hr := recoil_control q A hq t ht
  have hu := inverse_channel_control q A hA hq hqi S U d h h0 t ht hs
  have hR : 0 ≤ recoilScale m A := (abs_nonneg _).trans hr.value
  have hU : 0 ≤ inverseChannelScale m A := (abs_nonneg _).trans hu.value
  have hrr := scalar_mul hR hR (abs_nonneg t) hr hr
  have hh := scalar_mul (by positivity : 0 ≤ 2*recoilScale m A*recoilScale m A)
    hU (abs_nonneg t) hrr hu
  convert hh using 1
  · funext x; simp only [pow_two]
  · unfold propagatorScale; ring

#print axioms momentum_control
#print axioms propagator_control
#print axioms inverse_channel_control
end Color.MultiSoftFactorControl
