import GluonHardness.ActualCountingScoreParameters
import Lean.Util.CollectAxioms
open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``SourceCountingReduction.ActualCountingScoreParameters.Sizes,
      ``SourceCountingReduction.ActualCountingScoreParameters.sizesEncoding,
      ``SourceCountingReduction.ActualCountingScoreParameters.Input,
      ``SourceCountingReduction.ActualCountingScoreParameters.inputEncoding,
      ``SourceCountingReduction.ActualCountingScoreParameters.weightBound,
      ``SourceCountingReduction.ActualCountingScoreParameters.target,
      ``SourceCountingReduction.ActualCountingScoreParameters.prepare,
      ``SourceCountingReduction.ActualCountingScoreParameters.count,
      ``SourceCountingReduction.ActualCountingScoreParameters.queries,
      ``SourceCountingReduction.ActualCountingScoreParameters.prepare_polytime,
      ``SourceCountingReduction.ActualCountingScoreParameters.count_polytime,
      ``SourceCountingReduction.ActualCountingScoreParameters.queries_polytime,
      ``SourceCountingReduction.ActualCountingScoreParameters.weights_eq,
      ``SourceCountingReduction.ActualCountingScoreParameters.weights_bound,
      ``SourceCountingReduction.ActualCountingScoreParameters.weights_nonzero,
      ``SourceCountingReduction.ActualCountingScoreParameters.target_value,
      ``SourceCountingReduction.ActualCountingScoreParameters.count_correct_local,
      ``SourceCountingReduction.ActualCountingScoreParameters.count_sample_local] do
    let axs ← collectAxioms name
    unless (axs.filter fun ax => !allowed.contains ax).isEmpty do
      throwError "Unexpected axioms {name}: {axs}"
  logInfo "ActualCountingScoreParameters inventory passed (18)."
