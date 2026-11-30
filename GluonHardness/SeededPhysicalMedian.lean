import GluonHardness.ActualFractionSanitize
import GluonHardness.ParameterizedCoalitionRuntime

/-! Literal random-tape slicing and median evaluation. Statistical correctness
and a common polynomial tape-length budget are proved separately. -/
namespace SourceCountingReduction.SeededPhysicalMedian
open Turing.MultiTapeTM RationalInterpolationRuntime
abbrev Parameters := Nat × Nat × List Bool
abbrev parametersEncoding := encPair encUnary (encPair encUnary encBits)
abbrev evaluatorEncoding := encPair SharedPhysicalQueryRuntime.queryEncoding encBits

def evaluate (F : SharedPhysicalQuery.Query × List Bool → Fraction)
    (z : Parameters × SharedPhysicalQuery.Query) : Fraction :=
  ActualFractionMedian.median ((List.range (2*z.1.1)).map (fun i =>
    ActualFractionSanitize.sanitize (F (z.2,(z.1.2.2.drop (i*z.1.2.1)).take z.1.2.1))))

set_option maxHeartbeats 1000000
attribute [local fun_prop] ActualFractionMedian.median_polytime

theorem evaluate_polytime (F : SharedPhysicalQuery.Query × List Bool → Fraction)
    (hF : ComputableInPolyTime F evaluatorEncoding fractionEncoding) :
    ComputableInPolyTime (evaluate F)
      (encPair parametersEncoding SharedPhysicalQueryRuntime.queryEncoding) fractionEncoding := by
  unfold evaluate
  fun_prop

def decide (F : SharedPhysicalQuery.Query × List Bool → Fraction)
    (z : Parameters × ActualCoalitionEvaluator.Input) : Bool :=
  ActualCoalitionEvaluator.decide (fun q => evaluate F (z.1,q)) z.2

theorem decide_polytime (F : SharedPhysicalQuery.Query × List Bool → Fraction)
    (hF : ComputableInPolyTime F evaluatorEncoding fractionEncoding) :
    ComputableInPolyTime (decide F)
      (encPair parametersEncoding ActualCoalitionEvaluatorRuntime.inputEncoding) encBool :=
  ParameterizedCoalitionRuntime.decide_polytime parametersEncoding (evaluate F) (evaluate_polytime F hF)

#print axioms evaluate_polytime
#print axioms decide_polytime
end SourceCountingReduction.SeededPhysicalMedian
