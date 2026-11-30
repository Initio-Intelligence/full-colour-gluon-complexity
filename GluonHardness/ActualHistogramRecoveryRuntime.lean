import GluonHardness.ActualHistogramRecovery
import GluonHardness.EncodedHistogramEnumerationRuntime

namespace SourceCountingReduction.ActualHistogramRecoveryRuntime
open Turing.MultiTapeTM ActualHistogramRecovery RationalInterpolationRuntime
open GaussianRecoveryRuntime IntegerCoefficientRuntime EncodedHistogramEnumerationRuntime
abbrev inputEncoding := encPair encUnary (encList fractionEncoding)
attribute [local fun_prop] samples_polytime coefficient_polytime
set_option maxHeartbeats 1000000

theorem terms_polytime : ComputableInPolyTime
    (fun p : Nat × List Fraction => terms p.1 p.2) inputEncoding (encList fractionEncoding) := by
  unfold terms
  apply ComputableInPolyTime.mapWithInput (encA := encPair encUnary fractionEncoding)
  · fun_prop
  · fun_prop

theorem recover_polytime : ComputableInPolyTime
    (fun p : Nat × List Fraction => recover p.1 p.2) inputEncoding fractionEncoding := by
  apply (sumFractions_polytime.comp terms_polytime).of_enc_eq
  intro p
  rfl

#print axioms terms_polytime
#print axioms recover_polytime
end SourceCountingReduction.ActualHistogramRecoveryRuntime
