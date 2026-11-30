import GluonHardness.MultiSoftAmplitudeError
import GluonHardness.MultiSoftControlDyadic
import GluonHardness.TreeDiagramCount

/-! Explicit polynomial dyadic guards for the actual finite-energy full norm error. -/
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
namespace Color.MultiSoftAmplitudePrecision
open FourGluonSeed TreeAmplitudeModel TreePartitions MultiSoftAmplitudeError MultiSoftQuantitativeTree
open MultiSoftControlDyadic MultiSoftDyadicBounds MultiSoftFactorControl MultiSoftPolarizationControl
open MultiSoftCoefficientBound NormalizedTreeBounds

def controlGuard (m g b : ℕ) : ℕ := 64*m+24*g+b+355
def diagramGuard (m : ℕ) : ℕ := 2*(4+m)*(6+m)
def amplitudeGuard (m g b : ℕ) : ℕ :=
  2+controlGuard m g b+diagramGuard m+(18+controlGuard m g b)*uniformWeight m
def errorGuard (m g b : ℕ) : ℕ :=
  4*(4+m)+1+(uniformWeight m+1)+2*amplitudeGuard m g b
def precisionGuard (m g b : ℕ) : ℕ :=
  errorGuard m g b+variationGuard m g+9+(3*m+g+13)

theorem precisionGuard_eq (m g b : ℕ) :
    precisionGuard m g b = 388*m^2+144*m*g+6*m*b+3728*m+541*g+22*b+8418 := by
  unfold precisionGuard errorGuard amplitudeGuard controlGuard diagramGuard uniformWeight variationGuard
  ring

theorem control_dyadic (m g b : ℕ) : control m (2^g) (2^b) ≤ (2 : ℝ)^controlGuard m g b := by
  have hpol0 : 0 ≤ polarizationScale m (2^g) (2^b) := by
    simp only [polarizationScale,transportScale,outgoingScale,inverseRecoilScale,recoilScale,rBound,qBound]; positivity
  have hp0 : 0 ≤ propagatorScale m (2^g) := by
    unfold propagatorScale recoilScale rBound qBound inverseChannelScale
      MultiSoftUnitBounds.variationScale channelBound; positivity
  have hm0 : 0 ≤ momentumScale m (2^g) := by
    simp only [momentumScale,momentumBound,firstBound,rBound,qBound,inverseRecoilScale,recoilScale]; positivity
  have hmul := dyadic_mul (m+4) (16*m+7*g+58)
    (show (4+(m : ℝ)) ≤ 2^(m+4) by simpa [Nat.cast_add,Nat.cast_ofNat,add_comm] using nat_dyadic (m+4))
    (momentum_scale m g) hm0
  have hpure := dyadic_mul ((m+1)+m) g
    (dyadic_mul (m+1) m (by simpa using nat_dyadic (m+1)) (nat_dyadic m) (by positivity))
    (le_rfl : (2 : ℝ)^g ≤ 2^g) (by positivity)
  have hsq : ((m : ℝ)+4)^2 ≤ (2 : ℝ)^((m+4)*2) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by simpa using nat_dyadic (m+4)) 2
  have hpower := dyadic_mul 2 ((m+4)*2) (by norm_num : (3 : ℝ) ≤ 2^2) hsq (sq_nonneg _)
  have h1 := dyadic_add 0 (5*m+2*g+b+24) (by norm_num : (1 : ℝ) ≤ 2^0) (polarization_scale m g b)
  have h2 := dyadic_add _ (38*m+14*g+153) h1 (propagator_scale m g)
  have h3 := dyadic_add _ _ h2 hmul
  have h4 := dyadic_add _ _ h3 hpure
  have h5 := dyadic_add _ _ h4 hpower
  unfold MultiSoftAmplitudeError.control totalControl
  rw [abs_of_nonneg hpol0,abs_of_nonneg hp0,abs_of_nonneg (mul_nonneg (by positivity) hm0),
    abs_of_nonneg (by positivity : 0 ≤ ((m : ℝ)+1)*m*2^g)]
  exact h5.trans (pow_le_pow_right₀ (by norm_num) (by unfold controlGuard; omega))

theorem diagram_dyadic (m : ℕ) :
    ((diagrams (Finset.univ.erase (0 : Fin (4+m)))).card : ℝ) ≤ (2 : ℝ)^diagramGuard m := by
  have hh := TreeDiagramCount.diagram_count_dyadic (Finset.univ.erase (0 : Fin (4+m)))
  simp only [Diagram,Fintype.card_coe] at hh
  have he : 2*(4+m)*(4+m+2)=diagramGuard m := by unfold diagramGuard; ring
  rw [he] at hh
  exact_mod_cast hh

theorem amplitude_nonneg (m : ℕ) (A B : ℝ) : 0 ≤ amplitudeBound m A B := by
  have hK := (totalControl_bounds m A (polarizationScale m A B)).1
  unfold amplitudeBound MultiSoftAmplitudeError.control
  have hh := cap_nonneg (show 0 ≤ totalControl m A (polarizationScale m A B) by linarith)
  positivity

theorem amplitude_dyadic (m g b : ℕ) :
    amplitudeBound m (2^g) (2^b) ≤ (2 : ℝ)^amplitudeGuard m g b := by
  have hK := (totalControl_bounds m (2^g) (polarizationScale m (2^g) (2^b))).1
  have hc0 : 0 ≤ cap (control m (2^g) (2^b)) := cap_nonneg (by change 0 ≤ totalControl _ _ _; linarith)
  have hc := dyadic_mul 18 (controlGuard m g b) (by norm_num : (262144 : ℝ) ≤ 2^18)
    (control_dyadic m g b) (by change 0 ≤ totalControl _ _ _; linarith)
  have hcp : (cap (control m (2^g) (2^b)))^(uniformWeight m) ≤
      (2 : ℝ)^((18+controlGuard m g b)*uniformWeight m) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ hc0 hc _
  have h1 := dyadic_mul (diagramGuard m) ((18+controlGuard m g b)*uniformWeight m)
    (diagram_dyadic m) hcp (pow_nonneg hc0 _)
  have h2 := dyadic_mul 2 (controlGuard m g b) (by norm_num : (4 : ℝ) ≤ 2^2)
    (control_dyadic m g b) (by change 0 ≤ totalControl _ _ _; linarith)
  have h3 := dyadic_mul _ _ h2 h1 (by positivity)
  change 4*control m (2^g) (2^b)*(_*_) ≤ _
  exact h3.trans (pow_le_pow_right₀ (by norm_num) (by unfold amplitudeGuard; omega))

def errorCoefficient (m : ℕ) (A B : ℝ) : ℝ :=
  (16 : ℝ)^(4+m)*2*((uniformWeight m : ℝ)+1)*(amplitudeBound m A B)^2

theorem error_coefficient_dyadic (m g b : ℕ) :
    errorCoefficient m (2^g) (2^b) ≤ (2 : ℝ)^errorGuard m g b := by
  have hs : (amplitudeBound m (2^g) (2^b))^2 ≤ (2 : ℝ)^(amplitudeGuard m g b*2) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (amplitude_nonneg _ _ _) (amplitude_dyadic m g b) 2
  have h16 : (16 : ℝ)^(4+m) ≤ (2 : ℝ)^(4*(4+m)) := by
    rw [pow_mul]; norm_num
  have h1 := dyadic_mul (4*(4+m)) 1 h16 (by norm_num : (2 : ℝ) ≤ 2^1) (by norm_num)
  have h2 := dyadic_mul _ (uniformWeight m+1) h1
    (show (uniformWeight m : ℝ)+1 ≤ 2^(uniformWeight m+1) by simpa using nat_dyadic (uniformWeight m+1)) (by positivity)
  have h3 := dyadic_mul _ _ h2 hs (sq_nonneg _)
  change (16 : ℝ)^(4+m)*2*((uniformWeight m : ℝ)+1)*(amplitudeBound m (2^g) (2^b))^2 ≤ _
  exact h3.trans (pow_le_pow_right₀ (by norm_num) (by unfold errorGuard; omega))

theorem radius_bounds (m g b L k : ℕ) (hk : L+precisionGuard m g b ≤ k) :
    recoilScale m (2^g)*|(1/2 : ℝ)^k| ≤ 2 ∧
    MultiSoftUnitBounds.variationScale m (2^g)*|(1/2 : ℝ)^k| ≤ 1/512 := by
  rw [abs_of_nonneg (by positivity : 0 ≤ (1/2 : ℝ)^k)]
  have hr := dyadic_product_tail _ (3*m+g+13) 0 k (recoil_scale m g)
    (by unfold precisionGuard at hk; omega)
  constructor
  · norm_num at hr; linarith
  · exact dyadic_radius m g k (by unfold precisionGuard at hk; omega)

theorem full_error_dyadic {m : ℕ} (q : Fin m → R4)
    (hq : MultiSoftChannelUnits.DirectionSeparation q) (E : Fin m → Fin 2 → R4)
    (g b L k : ℕ) (hbound : ∀ i μ, |q i μ| ≤ (2 : ℝ)^g)
    (hE : ∀ i a μ, |E i a μ| ≤ (2 : ℝ)^b)
    (hqi : ∀ i μ, ∃ z : ℤ, (4 : ℝ)*q i μ=(z : ℝ))
    (hk : L+precisionGuard m g b ≤ k) :
    |(((1/2 : ℝ)^k)^(normalizationPower m))^2*TreeInclusiveObservable.squaredNorm
      (MultiSoftRecoil.fullMomenta q (MultiSoftPolynomial.diagonalEnergy ((1/2 : ℝ)^k)))
      (MultiSoftRecoil.fullPolarizations q E (MultiSoftPolynomial.diagonalEnergy ((1/2 : ℝ)^k))) 0-
      referenceValue q hq E| ≤ (1/2 : ℝ)^L := by
  have hr := radius_bounds m g b L k hk
  have ht : |(1/2 : ℝ)^k| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have hh := MultiSoftAmplitudeError.full_error q hq E (2^g) (2^b) (by positivity) (by positivity)
    hbound hE hqi ((1/2 : ℝ)^k) (by positivity) ht hr.1 hr.2
  have hb := dyadic_product_tail _ (errorGuard m g b) L k (error_coefficient_dyadic m g b)
    (by unfold precisionGuard at hk; omega)
  apply hh.trans
  rw [abs_of_nonneg (by positivity)]
  convert hb using 1
  unfold errorCoefficient
  ring

#print axioms full_error_dyadic
#print axioms control_dyadic
#print axioms amplitude_dyadic
#print axioms error_coefficient_dyadic
#print axioms radius_bounds
end Color.MultiSoftAmplitudePrecision
