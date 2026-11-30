import GluonHardness.ActualGridRecovery
import GluonHardness.ActualTwoStageRecoveryRuntime
import GluonHardness.OracleRescalingRuntime

namespace SourceCountingReduction.ActualGridRecoveryRuntime
open Turing.MultiTapeTM ActualGridRecovery RationalInterpolationRuntime
open ParentCoordinateRuntime GaussianInterpolationRuntime
set_option maxHeartbeats 1000000
abbrev parameterEncoding := encPair (encPair parentEncoding parentEncoding) (encPair encUnary encUnary)
abbrev inputEncoding := encPair parameterEncoding (encList (encList fractionEncoding))
abbrev rowInputEncoding := encPair parameterEncoding (encPair encUnary (encList fractionEncoding))

@[fun_prop] theorem scaled_polytime : ComputableInPolyTime
    (fun p : (Nat × Nat) × Fraction => scaled p.1.1 p.1.2 p.2)
    OracleRescalingRuntime.inputEncoding GaussianInterpolationRuntime.gaussianEncoding := by
  unfold scaled
  exact OracleRescalingRuntime.rescale_polytime.prod (by fun_prop)

theorem row_polytime : ComputableInPolyTime
    (fun p : Parameters × (Nat × List Fraction) => row p.1 p.2.1 p.2.2)
    rowInputEncoding ActualTwoStageRecoveryRuntime.rowEncoding := by
  have hn := innerNodes_polytime.comp (show ComputableInPolyTime
    (fun p : Parameters × (Nat × List Fraction) => (p.1.1,(p.1.2.1,(p.2.1 : Int))))
    rowInputEncoding legalityEncoding by fun_prop)
  unfold row
  apply ComputableInPolyTime.prod
  · fun_prop
  · apply ComputableInPolyTime.mapWithInput (encA := encPair encUnary fractionEncoding)
    · exact (ComputableInPolyTime.zip encUnary fractionEncoding).comp (hn.prod (by fun_prop))
    · apply ComputableInPolyTime.prod
      · exact ComputableInPolyTime.intBin_natCast.comp
          (ComputableInPolyTime.unary_to_binary.comp (show ComputableInPolyTime
            (fun p : (Parameters × (Nat × List Fraction)) × (Nat × Fraction) => p.2.1)
            (encPair rowInputEncoding (encPair encUnary fractionEncoding)) encUnary by fun_prop))
      · have hs := scaled_polytime.comp (show ComputableInPolyTime
          (fun p : (Parameters × (Nat × List Fraction)) × (Nat × Fraction) =>
            (p.1.1.2,p.2.2))
          (encPair rowInputEncoding (encPair encUnary fractionEncoding))
          OracleRescalingRuntime.inputEncoding by fun_prop)
        apply hs.of_enc_eq
        intro p
        rfl

theorem rows_polytime : ComputableInPolyTime rows inputEncoding
    (encList ActualTwoStageRecoveryRuntime.rowEncoding) := by
  have hn := outerNodes_polytime.comp (show ComputableInPolyTime
    (fun x : Input => (x.1.1,x.1.2.1)) inputEncoding nodeEncoding by fun_prop)
  unfold rows
  apply ComputableInPolyTime.mapWithInput (encA := encPair encUnary (encList fractionEncoding))
  · exact (ComputableInPolyTime.zip encUnary (encList fractionEncoding)).comp (hn.prod (by fun_prop))
  · exact row_polytime.comp (show ComputableInPolyTime
      (fun p : Input × (Nat × List Fraction) => (p.1.1,p.2))
      (encPair inputEncoding (encPair encUnary (encList fractionEncoding))) rowInputEncoding by fun_prop)

theorem recover_polytime : ComputableInPolyTime recover inputEncoding
    GaussianInterpolationRuntime.gaussianEncoding := by
  have hp : ComputableInPolyTime (fun x : Input => (x.1.1,x.1.2.1)) inputEncoding
      EncodedCurrentTrailingRuntime.compilerEncoding := by fun_prop
  apply (ActualTwoStageRecoveryRuntime.recover_polytime.comp (hp.prod rows_polytime)).of_enc_eq
  intro x
  rfl

#print axioms scaled_polytime
#print axioms row_polytime
#print axioms rows_polytime
#print axioms recover_polytime
end SourceCountingReduction.ActualGridRecoveryRuntime
