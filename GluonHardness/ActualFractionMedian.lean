import GluonHardness.ActualWeightedThresholdRuntime

/-! A literal quadratic-search median. Comparisons normalize denominator signs;
invalid fractions can be sanitized before invoking this total program. -/
namespace SourceCountingReduction.ActualFractionMedian
open RationalInterpolationRuntime ActualWeightedThreshold Turing.MultiTapeTM

def balanced (xs : List Fraction) (a : Fraction) : Bool :=
  decide (xs.length ≤ 2*(xs.filter (fun b => lessEqual b a)).length) &&
    decide (xs.length ≤ 2*(xs.filter (fun b => lessEqual a b)).length)

def median (xs : List Fraction) : Fraction :=
  (xs.filter (balanced xs)).getD 0 (0,1)

abbrev rankedEncoding := encPair (encList fractionEncoding) fractionEncoding

@[fun_prop] theorem balanced_polytime : ComputableInPolyTime
    (fun p : List Fraction × Fraction => balanced p.1 p.2) rankedEncoding encBool := by
  unfold balanced
  fun_prop

theorem median_polytime : ComputableInPolyTime median
    (encList fractionEncoding) fractionEncoding := by
  have hf : ComputableInPolyTime (fun xs : List Fraction => xs.filter (balanced xs))
      (encList fractionEncoding) (encList fractionEncoding) := by
    apply ComputableInPolyTime.filterWithInput
    · fun_prop
    · exact balanced_polytime
  unfold median
  fun_prop

#print axioms balanced_polytime
#print axioms median_polytime
end SourceCountingReduction.ActualFractionMedian
