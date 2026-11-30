import GluonHardness.RandomizedCountingSampleBatch
import GluonHardness.RandomizedCountingSampleBatchCorrect
import Lean.Util.CollectAxioms
open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``SourceCountingReduction.RandomizedCountingSampleBatch.inputEncoding,
      ``SourceCountingReduction.RandomizedCountingSampleBatch.queryListEncoding,
      ``SourceCountingReduction.RandomizedCountingSampleBatch.querySize,
      ``SourceCountingReduction.RandomizedCountingSampleBatch.repeats,
      ``SourceCountingReduction.RandomizedCountingSampleBatch.blockSize,
      ``SourceCountingReduction.RandomizedCountingSampleBatch.coins,
      ``SourceCountingReduction.RandomizedCountingSampleBatch.querySize_polytime,
      ``SourceCountingReduction.RandomizedCountingSampleBatch.repeats_polytime,
      ``SourceCountingReduction.RandomizedCountingSampleBatch.blockSize_polytime,
      ``SourceCountingReduction.RandomizedCountingSampleBatch.coins_polytime,
      ``SourceCountingReduction.RandomizedCountingSampleBatch.query_size_le,
      ``SourceCountingReduction.RandomizedCountingSampleBatch.blockSize_sufficient,
      ``SourceCountingReduction.RandomizedCountingSampleBatch.count,
      ``SourceCountingReduction.RandomizedCountingSampleBatch.count_polytime,
      ``SourceCountingReduction.RandomizedCountingSampleBatch.correct_count_local,
      ``SourceCountingReduction.RandomizedCountingSampleBatch.composed_mem_FBPP] do
    let axs ← collectAxioms name
    unless (axs.filter fun ax => !allowed.contains ax).isEmpty do
      throwError "Unexpected axioms {name}: {axs}"
  logInfo "RandomizedCountingSampleBatchAxioms inventory passed (16)."
