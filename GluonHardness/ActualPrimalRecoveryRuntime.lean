import GluonHardness.ActualPrimalRecovery
import GluonHardness.ActualWordRecoveryRuntime
import GluonHardness.ActualColoringPostprocessingRuntime
import GluonHardness.PrimalQueryRuntime

namespace SourceCountingReduction.ActualPrimalRecoveryRuntime
open Turing.MultiTapeTM ActualPrimalRecovery RationalInterpolationRuntime
abbrev repliesEncoding := encList (encList (encList fractionEncoding))
abbrev inputEncoding := encPair (encPair PrimalQueryRuntime.inputEncoding encUnary) repliesEncoding
set_option maxHeartbeats 1000000

theorem wordValues_polytime : ComputableInPolyTime wordValues inputEncoding (encList fractionEncoding) := by
  unfold wordValues
  apply ComputableInPolyTime.mapWithInput (encA := encPair encUnary (encList (encList fractionEncoding)))
  · fun_prop
  · apply (ActualWordRecoveryRuntime.recover_polytime.comp (show ComputableInPolyTime
      (fun p : Input × (Nat × List (List Fraction)) =>
        (EncodedPrimalQueries.parameters p.1.1.1 p.2.1,p.2.2))
      (encPair inputEncoding (encPair encUnary (encList (encList fractionEncoding))))
      ActualWordRecoveryRuntime.inputEncoding by fun_prop)).of_enc_eq
    intro p
    rfl

theorem recover_polytime : ComputableInPolyTime recover inputEncoding encIntBin := by
  have hp : ComputableInPolyTime (fun x : Input => (x.1.1.1,x.1.2)) inputEncoding
      (encPair encUnary encUnary) := by fun_prop
  apply (ActualColoringPostprocessingRuntime.recover_polytime.comp (hp.prod wordValues_polytime)).of_enc_eq
  intro x
  rfl

#print axioms wordValues_polytime
#print axioms recover_polytime
end SourceCountingReduction.ActualPrimalRecoveryRuntime
