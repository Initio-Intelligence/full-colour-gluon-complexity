import GluonHardness.ActualOuterRecovery
import GluonHardness.EncodedCurrentTrailingRuntime

set_option maxHeartbeats 1000000
namespace SourceCountingReduction.ActualOuterRecoveryRuntime
open Turing.MultiTapeTM ActualOuterRecovery
open GaussianInterpolationRuntime GaussianRecoveryFunctional
open EncodedCurrentDenominatorRuntime EncodedCurrentTrailingRuntime
abbrev sampleEncoding := encPair encIntBin GaussianInterpolationRuntime.gaussianEncoding
abbrev inputEncoding := encPair compilerEncoding (encList sampleEncoding)

theorem recover_polytime : ComputableInPolyTime ActualOuterRecovery.recover inputEncoding
    GaussianInterpolationRuntime.gaussianEncoding := by
  have hdata : ComputableInPolyTime
      (fun x : Input => x.2.map (fun r =>
        (r.1,(EncodedCurrentDenominator.outerFraction x.1.1.1 x.1.1.2 x.1.2 r.1,r.2))))
      inputEncoding (encList weightedSampleEncoding) := by
    apply ComputableInPolyTime.mapWithInput (encA := sampleEncoding)
    · fun_prop
    · have hw := outerFraction_polytime.comp
        (show ComputableInPolyTime (fun x : Input × (Int × GaussianInterpolationRuntime.GaussianFraction) =>
          (x.1.1.1,(x.1.1.2,x.2.1))) (encPair inputEncoding sampleEncoding) ParentCoordinateRuntime.legalityEncoding by fun_prop)
      fun_prop
  have hs : ComputableInPolyTime (fun x : Input => EncodedCurrentTrailing.recoveryScale x.1.1.1 x.1.1.2 x.1.2)
      inputEncoding GaussianInterpolationRuntime.gaussianEncoding :=
    recoveryScale_polytime.comp (show ComputableInPolyTime (fun x : Input => x.1) inputEncoding compilerEncoding by fun_prop)
  have ho : ComputableInPolyTime (fun x : Input => EncodedCurrentTrailing.residualOrder x.1.1.1 x.1.1.2 x.1.2)
      inputEncoding encUnary :=
    residualOrder_polytime.comp (show ComputableInPolyTime (fun x : Input => x.1) inputEncoding compilerEncoding by fun_prop)
  have hc := weightedCoefficient_polytime.comp (ho.prod hdata)
  apply (multiply_polytime.comp (hs.prod hc)).of_enc_eq
  intro x
  rfl

#print axioms recover_polytime
end SourceCountingReduction.ActualOuterRecoveryRuntime
