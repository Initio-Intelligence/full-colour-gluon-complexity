import GluonHardness.ActualCoalitionEvaluatorRuntime

/-! Uniform runtime when the evaluator captures an additional encoded input,
such as a random tape. The parameter is charged as part of the input. -/
namespace SourceCountingReduction.ParameterizedCoalitionRuntime
open Turing.MultiTapeTM RationalInterpolationRuntime ActualCoalitionEvaluator
set_option maxHeartbeats 1000000
attribute [local irreducible] EncodedCoalition.compile EncodedSubdivision.compile
  ActualCoalitionParameters.decide ActualPrimalRecovery.recover EncodedPrimalQueries.compile
attribute [local fun_prop] EncodedCoalitionRuntime.compile_polytime
  ActualPrimalRecoveryRuntime.recover_polytime PrimalQueryRuntime.compile_polytime
  ActualCoalitionParametersRuntime.decide_polytime

 theorem decide_polytime {P : Type} (encP : P ↪ List Bool)
    (F : P × SharedPhysicalQuery.Query → Fraction)
    (hF : ComputableInPolyTime F (encPair encP SharedPhysicalQueryRuntime.queryEncoding) fractionEncoding) :
    ComputableInPolyTime
      (fun z : P × Input => ActualCoalitionEvaluator.decide (fun q => F (z.1,q)) z.2)
      (encPair encP ActualCoalitionEvaluatorRuntime.inputEncoding) encBool := by
  unfold ActualCoalitionEvaluator.decide answers count ActualPrimalEvaluator.recover ActualPrimalEvaluator.replies
  fun_prop

#print axioms decide_polytime
end SourceCountingReduction.ParameterizedCoalitionRuntime
