import GluonHardness.RandomizedClassedScoreCorrect
import Lean.Util.CollectAxioms
open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``SourceCountingReduction.RandomizedClassedScoreEvaluator.inputEncoding,
      ``SourceCountingReduction.RandomizedClassedScoreEvaluator.queryListEncoding,
      ``SourceCountingReduction.RandomizedClassedScoreEvaluator.querySize,
      ``SourceCountingReduction.RandomizedClassedScoreEvaluator.repeats,
      ``SourceCountingReduction.RandomizedClassedScoreEvaluator.blockSize,
      ``SourceCountingReduction.RandomizedClassedScoreEvaluator.coins,
      ``SourceCountingReduction.RandomizedClassedScoreEvaluator.querySize_polytime,
      ``SourceCountingReduction.RandomizedClassedScoreEvaluator.repeats_polytime,
      ``SourceCountingReduction.RandomizedClassedScoreEvaluator.blockSize_polytime,
      ``SourceCountingReduction.RandomizedClassedScoreEvaluator.coins_polytime,
      ``SourceCountingReduction.RandomizedClassedScoreEvaluator.query_size_le,
      ``SourceCountingReduction.RandomizedClassedScoreEvaluator.blockSize_sufficient,
      ``SourceCountingReduction.RandomizedClassedScoreEvaluator.count,
      ``SourceCountingReduction.RandomizedClassedScoreEvaluator.count_polytime,
      ``SourceCountingReduction.RandomizedClassedScoreEvaluator.correct_count_local,
      ``SourceCountingReduction.RandomizedClassedScoreEvaluator.score_correct_count,
      ``SourceCountingReduction.RandomizedClassedScoreEvaluator.composed_mem_FBPP] do
    let axs ← collectAxioms name
    unless (axs.filter fun ax => !allowed.contains ax).isEmpty do
      throwError "Unexpected axioms for {name}: {axs}"
  logInfo "RandomizedClassedScoreAxioms strict inventory passed (17)."
