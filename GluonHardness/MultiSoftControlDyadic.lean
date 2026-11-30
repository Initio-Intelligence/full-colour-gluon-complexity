import GluonHardness.MultiSoftDyadicBounds
import GluonHardness.MultiSoftPolarizationControl

/-! Polynomial exponents bounding local quantitative control constants. -/
noncomputable section
set_option maxRecDepth 10000
namespace Color.MultiSoftControlDyadic
open MultiSoftDyadicBounds MultiSoftCoefficientBound MultiSoftFactorControl MultiSoftPolarizationControl

theorem recoil_scale (m g : ℕ) : recoilScale m (2^g) ≤ (2 : ℝ)^(3*m+g+13) := by
  have h := dyadic_mul (m+1) (2*m+g+12)
    (show (m : ℝ)+1 ≤ 2^(m+1) by exact_mod_cast (Nat.lt_two_pow_self (n:=m+1)).le)
    (r_dyadic m g) (by unfold rBound qBound; positivity)
  convert h using 1
  all_goals first | rfl | (congr 1; omega)

theorem inverse_recoil_scale (m g : ℕ) : inverseRecoilScale m (2^g) ≤ (2 : ℝ)^(3*m+g+14) := by
  have hR : 0 ≤ recoilScale m (2^g) := by unfold recoilScale rBound qBound; positivity
  have hb : inverseRecoilScale m (2^g) ≤ 1+recoilScale m (2^g) := by unfold inverseRecoilScale; linarith
  have hh := dyadic_add 0 (3*m+g+13) (by norm_num : (1 : ℝ) ≤ 2^0) (recoil_scale m g)
  apply hb.trans
  convert hh using 1
  all_goals first | rfl | (congr 1; omega)

theorem inverse_channel_scale (m g : ℕ) : inverseChannelScale m (2^g) ≤ (2 : ℝ)^(variationGuard m g+27) := by
  have hV : 0 ≤ MultiSoftUnitBounds.variationScale m (2^g) := by
    unfold MultiSoftUnitBounds.variationScale channelBound; positivity
  have hp := dyadic_mul 17 (variationGuard m g) (by norm_num : (131072 : ℝ) ≤ 2^17)
    (variation_dyadic m g) hV
  have hh := dyadic_add 9 (17+variationGuard m g) (by norm_num : (512 : ℝ) ≤ 2^9) hp
  convert hh using 1
  all_goals first | rfl | (congr 1; omega)

theorem momentum_scale (m g : ℕ) : momentumScale m (2^g) ≤ (2 : ℝ)^(16*m+7*g+58) := by
  have hM : 0 ≤ momentumBound m (2^g) := by unfold momentumBound firstBound rBound qBound; positivity
  have hR : 0 ≤ inverseRecoilScale m (2^g) := by unfold inverseRecoilScale recoilScale rBound qBound; positivity
  have h1 := dyadic_mul (2*m+1) (11*m+6*g+42)
    (show 2*(m : ℝ)+1 ≤ 2^(2*m+1) by exact_mod_cast (Nat.lt_two_pow_self (n:=2*m+1)).le)
    (momentum_dyadic m g) hM
  have h2 := dyadic_mul 1 ((2*m+1)+(11*m+6*g+42)) (by norm_num : (2 : ℝ) ≤ 2^1) h1 (by positivity)
  have hh := dyadic_mul (1+((2*m+1)+(11*m+6*g+42))) (3*m+g+14) h2 (inverse_recoil_scale m g) hR
  convert hh using 1
  all_goals first | rfl | (congr 1; omega)

theorem propagator_scale (m g : ℕ) : propagatorScale m (2^g) ≤ (2 : ℝ)^(38*m+14*g+153) := by
  have hR : 0 ≤ recoilScale m (2^g) := by unfold recoilScale rBound qBound; positivity
  have hU : 0 ≤ inverseChannelScale m (2^g) := by
    unfold inverseChannelScale MultiSoftUnitBounds.variationScale channelBound; positivity
  have hsq : (recoilScale m (2^g))^2 ≤ (2 : ℝ)^((3*m+g+13)*2) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ hR (recoil_scale m g) 2
  have h1 := dyadic_mul 2 ((3*m+g+13)*2) (by norm_num : (4 : ℝ) ≤ 2^2) hsq (sq_nonneg _)
  have hh := dyadic_mul (2+(3*m+g+13)*2) (variationGuard m g+27) h1 (inverse_channel_scale m g) hU
  convert hh using 1
  all_goals first | rfl | (congr 1; simp only [variationGuard]; omega)

theorem polarization_scale (m g b : ℕ) : polarizationScale m (2^g) (2^b) ≤ (2 : ℝ)^(5*m+2*g+b+24) := by
  have hQ : 0 ≤ qBound m (2^g) := by unfold qBound; positivity
  have hR : 0 ≤ inverseRecoilScale m (2^g) := by unfold inverseRecoilScale recoilScale rBound qBound; positivity
  have h1 := dyadic_mul (m+1) (m+g+3)
    (show (m : ℝ)+1 ≤ 2^(m+1) by exact_mod_cast (Nat.lt_two_pow_self (n:=m+1)).le)
    (q_dyadic m g) hQ
  have h2 := dyadic_mul 4 ((m+1)+(m+g+3)) (by norm_num : (16 : ℝ) ≤ 2^4) h1 (by positivity)
  have h3 := dyadic_mul (4+((m+1)+(m+g+3))) (3*m+g+14) h2 (inverse_recoil_scale m g) hR
  have hh := dyadic_add (0+b+1) ((4+((m+1)+(m+g+3)))+(3*m+g+14))
    (dyadic_add 0 b (by norm_num : (1 : ℝ) ≤ 2^0) le_rfl) h3
  convert hh using 1
  all_goals first | rfl | (congr 1; omega)

#print axioms propagator_scale
#print axioms momentum_scale
#print axioms polarization_scale
end Color.MultiSoftControlDyadic
