import GluonHardness.ActualTwoStageRecovery

set_option maxHeartbeats 1000000
namespace SourceCountingReduction.ActualTwoStageRecoveryRuntime
open Turing.MultiTapeTM ActualTwoStageRecovery GaussianInterpolationRuntime
abbrev rowEncoding := encPair encIntBin (encList ActualInnerRecoveryRuntime.sampleEncoding)
abbrev inputEncoding := encPair EncodedCurrentTrailingRuntime.compilerEncoding (encList rowEncoding)

theorem recover_polytime : ComputableInPolyTime ActualTwoStageRecovery.recover inputEncoding gaussianEncoding := by
  have hr : ComputableInPolyTime
      (fun x : Input => x.2.map (fun r =>
        (r.1,ActualInnerRecovery.recover ((x.1.1,(x.1.2,r.1)),r.2))))
      inputEncoding (encList ActualOuterRecoveryRuntime.sampleEncoding) := by
    apply ComputableInPolyTime.mapWithInput (encA := rowEncoding)
    · fun_prop
    · have hv := ActualInnerRecoveryRuntime.recover_polytime.comp
        (show ComputableInPolyTime (fun x : Input × Row =>
          ((x.1.1.1,(x.1.1.2,x.2.1)),x.2.2))
          (encPair inputEncoding rowEncoding) ActualInnerRecoveryRuntime.inputEncoding by fun_prop)
      fun_prop
  have hp : ComputableInPolyTime (fun x : Input => x.1) inputEncoding
      EncodedCurrentTrailingRuntime.compilerEncoding := by fun_prop
  apply (ActualOuterRecoveryRuntime.recover_polytime.comp (hp.prod hr)).of_enc_eq
  intro x
  rfl

#print axioms recover_polytime
end SourceCountingReduction.ActualTwoStageRecoveryRuntime
