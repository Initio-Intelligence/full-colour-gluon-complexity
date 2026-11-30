import GluonHardness.ActualPrimalEvaluator
import GluonHardness.ActualPrimalRecoveryRuntime

namespace SourceCountingReduction.ActualPrimalEvaluatorRuntime
open Turing.MultiTapeTM ActualPrimalEvaluator RationalInterpolationRuntime
abbrev inputEncoding := encPair PrimalQueryRuntime.inputEncoding encUnary
set_option maxHeartbeats 1000000

theorem replies_polytime (f : SharedPhysicalQuery.Query → Fraction)
    (hf : ComputableInPolyTime f SharedPhysicalQueryRuntime.queryEncoding fractionEncoding) :
    ComputableInPolyTime (replies f) PrimalQueryRuntime.inputEncoding ActualPrimalRecoveryRuntime.repliesEncoding := by
  unfold replies
  have hrow : ComputableInPolyTime (List.map f) (encList SharedPhysicalQueryRuntime.queryEncoding)
      (encList fractionEncoding) := by fun_prop
  have hfamily : ComputableInPolyTime (List.map (List.map f)) PrimalQueryRuntime.familyEncoding
      (encList (encList fractionEncoding)) := by fun_prop
  have hall : ComputableInPolyTime (List.map (List.map (List.map f)))
      (encList PrimalQueryRuntime.familyEncoding) ActualPrimalRecoveryRuntime.repliesEncoding := by fun_prop
  exact hall.comp PrimalQueryRuntime.compile_polytime

theorem recover_polytime (f : SharedPhysicalQuery.Query → Fraction)
    (hf : ComputableInPolyTime f SharedPhysicalQueryRuntime.queryEncoding fractionEncoding) :
    ComputableInPolyTime (recover f) inputEncoding encIntBin := by
  have hr := (replies_polytime f hf).comp (show ComputableInPolyTime
    (fun x : Input => x.1) inputEncoding PrimalQueryRuntime.inputEncoding by fun_prop)
  apply (ActualPrimalRecoveryRuntime.recover_polytime.comp
    ((show ComputableInPolyTime (fun x : Input => x) inputEncoding inputEncoding by fun_prop).prod hr)).of_enc_eq
  intro x
  rfl

#print axioms replies_polytime
#print axioms recover_polytime
end SourceCountingReduction.ActualPrimalEvaluatorRuntime
