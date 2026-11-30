import GluonHardness.ActualClassedScoreEvaluator
import Lean.Util.CollectAxioms
open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``SourceCountingReduction.ActualClassedScoreEvaluator.Input,
      ``SourceCountingReduction.ActualClassedScoreEvaluator.inputEncoding,
      ``SourceCountingReduction.ActualClassedScoreEvaluator.decoderInput,
      ``SourceCountingReduction.ActualClassedScoreEvaluator.count,
      ``SourceCountingReduction.ActualClassedScoreEvaluator.decoderInput_polytime,
      ``SourceCountingReduction.ActualClassedScoreEvaluator.count_polytime,
      ``SourceCountingReduction.ActualClassedScoreEvaluator.count_correct,
      ``SourceCountingReduction.ActualClassedScoreEvaluator.queries,
      ``SourceCountingReduction.ActualClassedScoreEvaluator.count_congr,
      ``SourceCountingReduction.ActualClassedScoreEvaluator.queries_polytime,
      ``SourceCountingReduction.ActualClassedScoreEvaluator.count_correct_local,
      ``SourceCountingReduction.ActualClassedScoreEvaluator.count_parameterized_polytime] do
    let axs ← collectAxioms name
    unless (axs.filter fun ax => !allowed.contains ax).isEmpty do
      throwError "Unexpected axioms for {name}: {axs}"
  logInfo "Actual classed score evaluator strict inventory passed (12)."
