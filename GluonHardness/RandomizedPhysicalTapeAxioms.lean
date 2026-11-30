import GluonHardness.RandomizedCoalitionCorrect
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``SourceCountingReduction.SeededMedianTapeSemantics.evaluate_ofFn,
      ``SourceCountingReduction.SeededMedianTapeSemantics.padded_good,
      ``SourceCountingReduction.SeededMedianTapeSemantics.batch_one_third,
      ``SourceCountingReduction.PhysicalMedianAccuracy.accurate_any_basis,
      ``SourceCountingReduction.PhysicalMedianAccuracy.sanitize_accurate,
      ``SourceCountingReduction.PhysicalMedianAccuracy.median_accurate,
      ``SourceCountingReduction.PhysicalMedianAccuracy.median_error_bound,
      ``SourceCountingReduction.PhysicalMedianBatch.error_bound,
      ``SourceCountingReduction.PhysicalMedianBatch.batch_one_third,
      ``SourceCountingReduction.PhysicalMedianBatch.tape_batch_one_third,
      ``SourceCountingReduction.RandomizedPhysicalEvaluator.coinCount,
      ``SourceCountingReduction.RandomizedPhysicalEvaluator.padded,
      ``SourceCountingReduction.RandomizedPhysicalEvaluator.coinCount_polytime,
      ``SourceCountingReduction.RandomizedPhysicalEvaluator.padded_polytime,
      ``SourceCountingReduction.RandomizedPhysicalEvaluator.Correct,
      ``SourceCountingReduction.RandomizedPhysicalEvaluator.padded_good,
      ``SourceCountingReduction.RandomizedCoalitionBudgets.inputEncoding,
      ``SourceCountingReduction.RandomizedCoalitionBudgets.queryListEncoding,
      ``SourceCountingReduction.RandomizedCoalitionBudgets.querySize,
      ``SourceCountingReduction.RandomizedCoalitionBudgets.repeats,
      ``SourceCountingReduction.RandomizedCoalitionBudgets.blockSize,
      ``SourceCountingReduction.RandomizedCoalitionBudgets.coins,
      ``SourceCountingReduction.RandomizedCoalitionBudgets.querySize_polytime,
      ``SourceCountingReduction.RandomizedCoalitionBudgets.repeats_polytime,
      ``SourceCountingReduction.RandomizedCoalitionBudgets.blockSize_polytime,
      ``SourceCountingReduction.RandomizedCoalitionBudgets.coins_polytime,
      ``SourceCountingReduction.RandomizedCoalitionBudgets.query_size_le,
      ``SourceCountingReduction.RandomizedCoalitionBudgets.blockSize_sufficient,
      ``SourceCountingReduction.RandomizedCoalitionBudgets.decide,
      ``SourceCountingReduction.RandomizedCoalitionBudgets.decide_polytime,
      ``SourceCountingReduction.RandomizedCoalitionCorrect.fixed_repetitions,
      ``SourceCountingReduction.RandomizedCoalitionCorrect.correct_count_local,
      ``SourceCountingReduction.RandomizedCoalitionCorrect.correct_count] do
    let axs ← collectAxioms name
    let unexpected := axs.filter fun ax => !allowed.contains ax
    unless unexpected.isEmpty do
      throwError "Unexpected axioms for {name}: {unexpected}"
  logInfo "Randomized physical tape and budget inventory passed (33)."
