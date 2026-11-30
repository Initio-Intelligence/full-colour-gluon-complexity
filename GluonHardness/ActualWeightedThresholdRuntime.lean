import GluonHardness.ActualWeightedThreshold
import GluonHardness.ActualClassedRecoveryRuntime
import GluonHardness.EncodedColoringRoundingRuntime
import Complexity.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int

namespace SourceCountingReduction.ActualWeightedThresholdRuntime
open Turing.MultiTapeTM ActualWeightedThreshold ActualClassedRecoveryRuntime RationalInterpolationRuntime
abbrev parameterEncoding := encPair (encPair fractionEncoding (sevenEncoding encIntUnary))
  (encPair encIntUnary (encList encUnary))
abbrev inputEncoding := encPair parameterEncoding (encList fractionEncoding)
set_option maxHeartbeats 1000000
attribute [local fun_prop] ActualClassedRecoveryRuntime.recover_polytime

@[fun_prop] theorem signedPower_polytime : ComputableInPolyTime
    (fun p : Fraction × Int => signedPower p.1 p.2) (encPair fractionEncoding encIntUnary) fractionEncoding := by
  have ha := ComputableInPolyTime.int_natAbs.comp (show ComputableInPolyTime
    (fun p : Fraction × Int => p.2) (encPair fractionEncoding encIntUnary) encIntUnary by fun_prop)
  have hp := powerFraction_polytime.comp ((show ComputableInPolyTime
    (fun p : Fraction × Int => p.1) (encPair fractionEncoding encIntUnary) fractionEncoding by fun_prop).prod ha)
  have hn := ComputableInPolyTime.int_neg.comp (show ComputableInPolyTime
    (fun p : Fraction × Int => p.2) (encPair fractionEncoding encIntUnary) encIntUnary by fun_prop)
  apply (hn.ite' (hp.snd'.prod hp.fst') hp).of_enc_eq
  intro p
  simp only [Function.comp_def,decide_eq_true_eq,signedPower]
@[fun_prop] theorem weights_polytime : ComputableInPolyTime
    (fun p : Fraction × ActualClassedRecovery.Seven Int => weights p.1 p.2)
    (encPair fractionEncoding (sevenEncoding encIntUnary)) (sevenEncoding fractionEncoding) := by
  unfold weights
  fun_prop
@[fun_prop] theorem transform_polytime : ComputableInPolyTime transform fractionEncoding fractionEncoding := by
  unfold transform
  fun_prop
@[fun_prop] theorem transformed_polytime : ComputableInPolyTime transformed
    (sevenEncoding fractionEncoding) (sevenEncoding fractionEncoding) := by
  unfold transformed
  fun_prop
@[fun_prop] theorem weightList_polytime : ComputableInPolyTime weightList
    (sevenEncoding fractionEncoding) (encList fractionEncoding) := by
  unfold weightList
  fun_prop
@[fun_prop] theorem edgeFactor_polytime : ComputableInPolyTime edgeFactor fractionEncoding fractionEncoding := by
  unfold edgeFactor
  fun_prop
@[fun_prop] theorem productFractions_polytime : ComputableInPolyTime productFractions
    (encList fractionEncoding) fractionEncoding := by
  unfold productFractions
  fun_prop
@[fun_prop] theorem prefactor_polytime : ComputableInPolyTime
    (fun p : ActualClassedRecovery.Seven Fraction × List Nat => prefactor p.1 p.2)
    (encPair (sevenEncoding fractionEncoding) (encList encUnary)) fractionEncoding := by
  unfold prefactor
  fun_prop
@[fun_prop] theorem partition_polytime : ComputableInPolyTime
    (fun p : Input => partition p.1 p.2) inputEncoding fractionEncoding := by
  have hz := weights_polytime.comp (show ComputableInPolyTime
    (fun p : Input => p.1.1) inputEncoding (encPair fractionEncoding (sevenEncoding encIntUnary)) by fun_prop)
  have hc : ComputableInPolyTime (fun p : Input => p.1.2.2) inputEncoding (encList encUnary) := by fun_prop
  have hp := prefactor_polytime.comp (hz.prod hc)
  have ht := transformed_polytime.comp hz
  have hd : ComputableInPolyTime (fun p : Input =>
      ((p.1.2.2.length,transformed (weights p.1.1.1 p.1.1.2)),p.2)) inputEncoding
      ActualClassedRecoveryRuntime.inputEncoding := by fun_prop
  have hr := ActualClassedRecoveryRuntime.recover_polytime.comp hd
  apply (GaussianRecoveryRuntime.mulFraction_polytime.comp (hp.prod hr)).of_enc_eq
  intro p
  rfl
@[fun_prop] theorem lessEqual_polytime : ComputableInPolyTime
    (fun p : Fraction × Fraction => lessEqual p.1 p.2)
    (encPair fractionEncoding fractionEncoding) encBool := by
  unfold lessEqual
  fun_prop

theorem decideThreshold_polytime : ComputableInPolyTime decideThreshold inputEncoding encBool := by
  unfold decideThreshold
  fun_prop

#print axioms signedPower_polytime
#print axioms productFractions_polytime
#print axioms partition_polytime
#print axioms decideThreshold_polytime
end SourceCountingReduction.ActualWeightedThresholdRuntime
