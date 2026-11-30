import GluonHardness.ActualCountingSampleBatch
import GluonHardness.ActualCountingSampleBatchSemantics
import Lean.Util.CollectAxioms
open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``SourceCountingReduction.ActualCountingSampleBatch.Input,
      ``SourceCountingReduction.ActualCountingSampleBatch.inputEncoding,
      ``SourceCountingReduction.ActualCountingSampleBatch.emptyData,
      ``SourceCountingReduction.ActualCountingSampleBatch.sampleInput,
      ``SourceCountingReduction.ActualCountingSampleBatch.answers,
      ``SourceCountingReduction.ActualCountingSampleBatch.recover,
      ``SourceCountingReduction.ActualCountingSampleBatch.queries,
      ``SourceCountingReduction.ActualCountingSampleBatch.sampleInput_polytime,
      ``SourceCountingReduction.ActualCountingSampleBatch.answers_polytime,
      ``SourceCountingReduction.ActualCountingSampleBatch.recover_polytime,
      ``SourceCountingReduction.ActualCountingSampleBatch.queries_polytime,
      ``SourceCountingReduction.ActualCountingSampleBatch.queries_mem,
      ``SourceCountingReduction.ActualCountingSampleBatch.answers_ofFn,
      ``SourceCountingReduction.ActualCountingSampleBatch.recover_congr,
      ``SourceCountingReduction.ActualCountingSampleBatch.score_parameterized_polytime,
      ``SourceCountingReduction.ActualCountingSampleBatch.recover_parameterized_polytime,
      ``SourceCountingReduction.ActualCountingSampleBatch.edgeCount_pos,
      ``SourceCountingReduction.ActualCountingSampleBatch.recover_correct_local] do
    let axs ← collectAxioms name
    unless (axs.filter fun ax => !allowed.contains ax).isEmpty do
      throwError "Unexpected axioms {name}: {axs}"
  logInfo "ActualCountingSampleBatchAxioms inventory passed (18)."
