import GluonHardness.ActualCoalitionParameters
import GluonHardness.ActualWeightedThresholdRuntime

namespace SourceCountingReduction.ActualCoalitionParametersRuntime
open Turing.MultiTapeTM ActualCoalitionParameters RationalInterpolationRuntime ActualClassedRecoveryRuntime
abbrev sizesEncoding := encPair (encPair encUnary encUnary) encUnary
abbrev inputEncoding := encPair sizesEncoding (encPair (encList encUnary) (encList fractionEncoding))
set_option maxHeartbeats 1000000

@[fun_prop] theorem coefficient_polytime : ComputableInPolyTime coefficient encUnary encIntUnary := by
  unfold coefficient
  fun_prop
@[fun_prop] theorem vertices_polytime : ComputableInPolyTime
    (fun p : Nat × Nat => vertices p.1 p.2) (encPair encUnary encUnary) encUnary := by
  unfold vertices
  fun_prop
@[fun_prop] theorem base_polytime : ComputableInPolyTime
    (fun p : Nat × Nat => base p.1 p.2) (encPair encUnary encUnary) fractionEncoding := by
  unfold base
  fun_prop
@[fun_prop] theorem weights_polytime : ComputableInPolyTime weights encUnary (sevenEncoding encIntUnary) := by
  unfold weights
  fun_prop
@[fun_prop] theorem threshold_polytime : ComputableInPolyTime
    (fun p : Sizes => threshold p.1.1 p.1.2 p.2) sizesEncoding encIntUnary := by
  unfold threshold
  fun_prop
@[fun_prop] theorem parameters_polytime : ComputableInPolyTime
    (fun p : Sizes × List Nat => parameters p.1 p.2)
    (encPair sizesEncoding (encList encUnary)) ActualWeightedThresholdRuntime.parameterEncoding := by
  have hs : ComputableInPolyTime (fun p : Sizes × List Nat => p.1)
      (encPair sizesEncoding (encList encUnary)) sizesEncoding := by fun_prop
  have hb := base_polytime.comp hs.fst'
  have hw := weights_polytime.comp hs.fst'.fst'
  have ht := threshold_polytime.comp hs
  have hc : ComputableInPolyTime (fun p : Sizes × List Nat => p.2)
      (encPair sizesEncoding (encList encUnary)) (encList encUnary) := by fun_prop
  apply ((hb.prod hw).prod (ht.prod hc)).of_enc_eq
  intro p
  rfl

theorem decide_polytime : ComputableInPolyTime decide inputEncoding encBool := by
  have hp : ComputableInPolyTime (fun x : Input => (parameters x.1 x.2.1,x.2.2))
      inputEncoding ActualWeightedThresholdRuntime.inputEncoding := by fun_prop
  apply (ActualWeightedThresholdRuntime.decideThreshold_polytime.comp hp).of_enc_eq
  intro x
  rfl

#print axioms base_polytime
#print axioms weights_polytime
#print axioms parameters_polytime
#print axioms decide_polytime
end SourceCountingReduction.ActualCoalitionParametersRuntime
