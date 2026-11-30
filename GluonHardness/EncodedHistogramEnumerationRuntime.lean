import GluonHardness.EncodedHistogramEnumeration
import GluonHardness.IntegerCoefficientRuntime

namespace SourceCountingReduction.EncodedHistogramEnumerationRuntime
open Turing.MultiTapeTM EncodedHistogramEnumeration RationalInterpolationRuntime
abbrev quadEncoding := encPair encUnary (encPair encUnary (encPair encUnary encUnary))
abbrev baseEncoding := encPair encUnary quadEncoding
set_option maxHeartbeats 1000000

@[fun_prop] theorem sumFour_polytime : ComputableInPolyTime sumFour quadEncoding encUnary := by
  unfold sumFour
  fun_prop

@[fun_prop] theorem candidates_polytime : ComputableInPolyTime candidates encUnary (encList quadEncoding) := by
  unfold candidates
  simp only [SProd.sprod,List.product]
  fun_prop

@[fun_prop] theorem indices_polytime : ComputableInPolyTime indices encUnary (encList quadEncoding) := by
  unfold indices
  fun_prop

@[fun_prop] theorem power_polytime : ComputableInPolyTime
    (fun p : Int × Nat => power p.1 p.2) (encPair encIntBin encUnary) encIntBin := by
  unfold power
  fun_prop

@[fun_prop] theorem base_polytime : ComputableInPolyTime
    (fun p : Nat × Quad => base p.1 p.2) baseEncoding encIntBin := by
  unfold base
  fun_prop

@[fun_prop] theorem sample_polytime : ComputableInPolyTime
    (fun p : Nat × Quad => sample p.1 p.2) baseEncoding sampleEncoding := by
  unfold sample
  fun_prop

theorem samples_polytime : ComputableInPolyTime samples encUnary (encList sampleEncoding) := by
  unfold samples
  apply ComputableInPolyTime.mapWithInput (encA := quadEncoding)
  · exact indices_polytime
  · exact sample_polytime

#print axioms candidates_polytime
#print axioms indices_polytime
#print axioms base_polytime
#print axioms samples_polytime
end SourceCountingReduction.EncodedHistogramEnumerationRuntime
