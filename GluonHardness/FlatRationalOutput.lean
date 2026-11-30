import GluonHardness.PhysicalRelativeEvaluation
import GluonHardness.PhysicalCellBitCost

namespace Color.FlatRationalOutput
open Turing.MultiTapeTM SourceCountingReduction RationalInterpolationRuntime GaussianRecoveryRuntime
open BinaryScatteringPreparation PhysicalRelativeEvaluation BoundedPhysicalScalars
abbrev Args := (ℕ×ℕ)×ℤ
abbrev enc := encPair (encPair encUnary encUnary) encIntBin

/-- Emit a signed binary numerator and a positive binary denominator. -/
def output (g : ℚ) (t : Args) : Fraction :=
  let m := t.1.1-2
  (t.2*((g.num.natAbs^2)^m:ℕ),(((g.den^2)^m)*2^t.1.2:ℕ))

theorem output_time (g : ℚ) : ComputableInPolyTime (output g) enc fractionEncoding := by
  have hm : ComputableInPolyTime (fun t : Args => t.1.1-2) enc encUnary := by fun_prop
  have hb : ComputableInPolyTime (fun t : Args => t.1.2) enc encUnary := by fun_prop
  have u := ComputableInPolyTime.binary_pow' (.const (g.num.natAbs^2)) hm
  have v := ComputableInPolyTime.binary_pow' (.const (g.den^2)) hm
  have d := ComputableInPolyTime.binary_pow' (.const 2) hb
  exact (ComputableInPolyTime.intBin_mul' (.snd _ _) (ComputableInPolyTime.intBin_natCast.comp u)).prod
    (ComputableInPolyTime.intBin_natCast.comp (ComputableInPolyTime.binary_mul' v d))

theorem output_exact (g : ℚ) (n b : ℕ) (z : ℤ) :
    Rep (output g ((n,b),z)) ((g^2)^(n-2)*(z:ℚ)/2^b) := by
  constructor
  · simp only [output,ne_eq,Int.natCast_eq_zero]; positivity
  · unfold output value; dsimp only; push_cast
    rw [sq_abs]
    conv_rhs => rw [←Rat.num_div_den g]
    rw [div_pow,div_pow]; ring

theorem output_size (n b B : ℕ) (v : Word b B) : (enc ((n,b),v.raw)).length≤4*(n+b+B+2) := by
  have h := word_bits v
  simp only [enc,length_encPair,encUnary_apply,List.length_replicate]; omega

theorem relative (g : ℚ) {m L} (p : PhysicalMHVFloor.Leg m → RationalMomentumHeight.Q4)
    (ht : ∀ i,RationalMomentumHeight.Height L (p i))
    (hn : ∀ i,RationalMomentumHeight.dot (p i) (p i)=0) (r : PhysicalMHVFloor.Leg m) (k : ℕ)
    (hc : MultiSoftFiniteKinematics.AllChannelsNonzero (fun i => RationalPolarizationFrame.liftQ (p i)))
    (hcons : ∑ i,RationalPolarizationFrame.liftQ (p i)=0) :
    let n := 4+m
    let j := k+floorBits n L
    let b := RoundedPhysicalEvaluator.precision n L j
    let out := output g ((n,b),(FlatPhysicalRegisterProgram.evaluate n L j (encoded p) r).raw)
    let S := FixedCouplingTreeMagnitude.helicityNorm g (fun i => RationalPolarizationFrame.liftQ (p i))
      (PreparedPhysicalEvaluator.pols p) r
    out.2≠0 ∧ |(value out:ℝ)-S|≤(1/2:ℝ)^k*S := by
  dsimp only
  obtain ⟨hd,hv⟩ := output_exact g (4+m) (RoundedPhysicalEvaluator.precision (4+m) L (k+floorBits (4+m) L))
    (FlatPhysicalRegisterProgram.evaluate (4+m) L (k+floorBits (4+m) L) (encoded p) r).raw
  exact ⟨hd,by rw [hv]; exact flat_relative g p ht hn r k hc hcons⟩

end Color.FlatRationalOutput
