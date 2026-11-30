import GluonHardness.ActualInnerRecovery
import GluonHardness.EncodedCurrentDenominatorRuntime

set_option maxHeartbeats 2000000
namespace SourceCountingReduction.ActualInnerRecoveryRuntime
open Turing.MultiTapeTM ActualInnerRecovery
open GaussianInterpolationRuntime GaussianRecoveryFunctional
open EncodedCurrentDenominatorRuntime
abbrev sampleEncoding := encPair encIntBin GaussianInterpolationRuntime.gaussianEncoding
abbrev inputEncoding := encPair ParentCoordinateRuntime.legalityEncoding (encList sampleEncoding)

 theorem recover_polytime : ComputableInPolyTime ActualInnerRecovery.recover inputEncoding
    GaussianInterpolationRuntime.gaussianEncoding := by
  have hdata : ComputableInPolyTime
      (fun x : Input => x.2.map (fun r =>
        (r.1,(EncodedCurrentDenominator.innerFraction x.1.1.1 x.1.1.2 x.1.2.1 x.1.2.2 r.1,r.2))))
      inputEncoding (encList weightedSampleEncoding) := by
    apply ComputableInPolyTime.mapWithInput (encA := sampleEncoding)
    · fun_prop
    · have hw := innerFraction_polytime.comp
        (show ComputableInPolyTime (fun x : Input × (Int × GaussianInterpolationRuntime.GaussianFraction) =>
          (x.1.1,x.2.1)) (encPair inputEncoding sampleEncoding) ParentCoordinateRuntime.innerEncoding by fun_prop)
      fun_prop
  have hden : ComputableInPolyTime
      (fun x : Input => EncodedCurrentDenominator.outerFraction x.1.1.1 x.1.1.2 x.1.2.1 x.1.2.2)
      inputEncoding GaussianInterpolationRuntime.gaussianEncoding :=
    outerFraction_polytime.comp (show ComputableInPolyTime
      (fun x : Input => x.1) inputEncoding ParentCoordinateRuntime.legalityEncoding by fun_prop)
  refine (weightedAtI_polytime.comp (hdata.prod hden)).of_enc_eq ?_
  intro x
  rfl

#print axioms recover_polytime
end SourceCountingReduction.ActualInnerRecoveryRuntime
