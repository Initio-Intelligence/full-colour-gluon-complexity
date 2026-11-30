import GluonHardness.EncodedSATCountingBatchInput
import Lean.Util.CollectAxioms
open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [
    ``SourceCountingReduction.EncodedSATCountingBatchInput.compile,
    ``SourceCountingReduction.EncodedSATCountingBatchInput.compile_polytime,
    ``SourceCountingReduction.EncodedSATCountingBatchInput.base_lookup,
    ``SourceCountingReduction.EncodedSATCountingBatchInput.incidence,
    ``SourceCountingReduction.EncodedSATCountingBatchInput.compile_eq,
    ``SourceCountingReduction.EncodedSATCountingBatchInput.genus_zero,
    ``SourceCountingReduction.EncodedSATCountingBatchInput.incidence_left,
    ``SourceCountingReduction.EncodedSATCountingBatchInput.incidence_right,
    ``SourceCountingReduction.EncodedSATCountingBatchInput.dimensions,
    ``SourceCountingReduction.EncodedSATCountingBatchInput.target_eq,
    ``SourceCountingReduction.EncodedSATCountingBatchInput.incidence_length,
    ``SourceCountingReduction.EncodedSATCountingBatchInput.incidence_lookup,
    ``SourceCountingReduction.EncodedSATCountingBatchInput.count_eq_graph,
    ``SourceCountingReduction.EncodedSATCountingBatchInput.count_eq] do
    let axs ← collectAxioms name
    unless (axs.filter fun ax => !allowed.contains ax).isEmpty do
      throwError "Unexpected axioms {name}: {axs}"
  logInfo "Native SAT counting source inventory passed (14)."
