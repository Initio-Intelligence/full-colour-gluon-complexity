import GluonHardness.PhysicalMHVFloor
import GluonHardness.StreamingCoupledAccuracy
import GluonHardness.FlatPhysicalRegisterProgram

namespace Color.PhysicalRelativeEvaluation
open FourGluonSeed (R4)
open PhysicalMHVFloor RationalPolarizationFrame FixedCouplingTreeMagnitude MultiSoftFiniteKinematics
open Turing.MultiTapeTM SourceCountingReduction RationalInterpolationRuntime GaussianRecoveryRuntime
open BinaryScatteringPreparation PreparedPhysicalEvaluator
variable {m L : ℕ}

def floorBits (n L : ℕ) := 20*n*(L+1)

theorem unit_floor (p : Leg m → RationalMomentumHeight.Q4) (ht : ∀ i,RationalMomentumHeight.Height L (p i))
    (hn : ∀ i,RationalMomentumHeight.dot (p i) (p i)=0) (r : Leg m)
    (hc : AllChannelsNonzero (fun i => liftQ (p i))) (hcons : ∑ i,liftQ (p i)=0) :
    1/(2:ℝ)^floorBits (4+m) L ≤ TreeInclusiveObservable.squaredNorm (fun i => liftQ (p i)) (pols p) r := by
  have hv (i) : FourGluonSeed.dot (liftQ (p i)) (liftQ (p i))=0 := by rw [dot_cast,hn]; norm_num
  have hne (i) : p i≠0 := by
    intro h; apply hc.momenta_nonzero hv i; rw [h]; funext μ; simp [liftQ]
  have H := rational_floor_at 1 0 (by norm_num) p (pols p) ht r hv hc hcons (physicalBasis p hn hne)
  simpa [floorBits,factor,one_div] using H

theorem streaming (g : ℂ) (hg : g≠0) (ha : IsAlgebraic ℚ g) :
    ∃ scale : ℕ×ℕ → Fraction,ComputableInPolyTime scale (encPair encUnary encUnary) fractionEncoding ∧
    ∀ {m L} (p : Leg m → RationalMomentumHeight.Q4) (_ht : ∀ i,RationalMomentumHeight.Height L (p i))
      (_hn : ∀ i,RationalMomentumHeight.dot (p i) (p i)=0) (r : Leg m) (k : ℕ),
      let v := fun i => liftQ (p i)
      let out := StreamingCoupledAccuracy.evaluate scale (encoded p) r (floorBits (4+m) L) k
      AllChannelsNonzero v → (∑ i,v i)=0 → out.2≠0 ∧
        |(value out:ℝ)-helicityNorm g v (pols p) r|≤(1/2:ℝ)^k*helicityNorm g v (pols p) r := by
  obtain ⟨scale,ht,h⟩ := StreamingCoupledAccuracy.exists_evaluator g hg ha
  exact ⟨scale,ht,fun p ht hn r k hc hcons => h p r _ k (unit_floor p ht hn r hc hcons)⟩

/-- Rational readout of the bounded-register circuit, including the coupling. -/
def flat (g : ℚ) (n L k : ℕ) (p : Momenta) (r : Fin n) : ℚ :=
  let j := k+floorBits n L
  let b := RoundedPhysicalEvaluator.precision n L j
  (g^2)^(n-2)*((FlatPhysicalRegisterProgram.evaluate n L j p r).raw:ℚ)/2^b

theorem flat_relative (g : ℚ) (p : Leg m → RationalMomentumHeight.Q4) (ht : ∀ i,RationalMomentumHeight.Height L (p i))
    (hn : ∀ i,RationalMomentumHeight.dot (p i) (p i)=0) (r : Leg m) (k : ℕ)
    (hc : AllChannelsNonzero (fun i => liftQ (p i))) (hcons : ∑ i,liftQ (p i)=0) :
    let v := fun i => liftQ (p i)
    |(flat g (4+m) L k (encoded p) r:ℝ)-helicityNorm g v (pols p) r|≤(1/2:ℝ)^k*helicityNorm g v (pols p) r := by
  dsimp only
  let n := 4+m
  let j := k+floorBits n L
  let S := TreeInclusiveObservable.squaredNorm (fun i => liftQ (p i)) (pols p) r
  let A := Complex.normSq (g:ℂ)^(n-2)
  let y := DyadicCircuitEvaluation.decode (RoundedPhysicalEvaluator.precision n L j)
    (FlatPhysicalRegisterProgram.evaluate n L j (encoded p) r).raw
  have hv (i) : FourGluonSeed.dot (liftQ (p i)) (liftQ (p i))=0 := by rw [dot_cast,hn]; norm_num
  have hne (i) : p i≠0 := by intro h; apply hc.momenta_nonzero hv i; rw [h]; funext μ; simp [liftQ]
  have err : |y-S|≤1/2^j := FlatPhysicalRegisterProgram.absolute_error p ht hn hne r (by omega)
  have H : |y-S|≤(1/2:ℝ)^k*S := by
    apply err.trans
    calc
      _ = (1/2:ℝ)^k*(1/2^floorBits n L) := by simp [j,pow_add,div_eq_mul_inv,mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left (unit_floor p ht hn r hc hcons) (by positivity)
  have hA : 0≤A := pow_nonneg (Complex.normSq_nonneg _) _
  have cg : Complex.normSq (g:ℂ)=(g:ℝ)^2 := by rw [←Complex.ofReal_ratCast,Complex.normSq_ofReal,sq]
  have hy : (flat g n L k (encoded p) r:ℝ)=A*y := by
    simp only [flat,A,y,cg,j,DyadicCircuitEvaluation.decode,Rat.cast_div,Rat.cast_mul,
      Rat.cast_pow,Rat.cast_intCast,Rat.cast_ofNat,mul_div_assoc]
  rw [factor,hy]; change |A*y-A*S|≤(1/2:ℝ)^k*(A*S)
  rw [←mul_sub,abs_mul,abs_of_nonneg hA,mul_left_comm]
  exact mul_le_mul_of_nonneg_left H hA

end Color.PhysicalRelativeEvaluation
