import GluonHardness.EncodedActualSourceOrders
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [
      ``SourceCountingReduction.EncodedSourceOrders.edge,
      ``SourceCountingReduction.EncodedSourceOrders.successor,
      ``SourceCountingReduction.EncodedSourceOrders.next,
      ``SourceCountingReduction.EncodedSourceOrders.reversedAt,
      ``SourceCountingReduction.EncodedSourceOrders.variableTable,
      ``SourceCountingReduction.EncodedSourceOrders.reversals,
      ``SourceCountingReduction.EncodedSourceOrders.compile,
      ``SourceCountingReduction.EncodedSourceOrders.inputEncoding,
      ``SourceCountingReduction.EncodedSourceOrders.occurrences_polytime,
      ``SourceCountingReduction.EncodedSourceOrders.edge_polytime,
      ``SourceCountingReduction.EncodedSourceOrders.successor_polytime,
      ``SourceCountingReduction.EncodedSourceOrders.next_polytime,
      ``SourceCountingReduction.EncodedSourceOrders.reversedAt_polytime,
      ``SourceCountingReduction.EncodedSourceOrders.variableTable_polytime,
      ``SourceCountingReduction.EncodedSourceOrders.reversals_polytime,
      ``SourceCountingReduction.EncodedSourceOrders.compile_polytime,
      ``SourceCountingReduction.EncodedSourceOrders.edge_eq,
      ``SourceCountingReduction.EncodedSourceOrders.occurrence_get,
      ``SourceCountingReduction.EncodedSourceOrders.rotation_variable,
      ``SourceCountingReduction.EncodedSourceOrders.rotation_clause,
      ``SourceCountingReduction.EncodedSourceOrders.successor_variable,
      ``SourceCountingReduction.EncodedSourceOrders.successor_clause,
      ``SourceCountingReduction.EncodedSourceOrders.next_eq,
      ``SourceCountingReduction.EncodedSourceOrders.reversedAt_eq,
      ``SourceCountingReduction.EncodedSourceOrders.variableTable_length,
      ``SourceCountingReduction.EncodedSourceOrders.reversals_length,
      ``SourceCountingReduction.EncodedSourceOrders.variableTable_lookup,
      ``SourceCountingReduction.EncodedSourceOrders.reversals_lookup,
      ``SourceCountingReduction.EncodedSourceOrders.variableTable_eq,
      ``SourceCountingReduction.EncodedSourceOrders.reversals_eq,
      ``SourceCountingReduction.EncodedActualSourceOrders.compile,
      ``SourceCountingReduction.EncodedActualSourceOrders.compile_polytime,
      ``SourceCountingReduction.EncodedActualSourceOrders.variableTable_length,
      ``SourceCountingReduction.EncodedActualSourceOrders.reversals_length,
      ``SourceCountingReduction.EncodedActualSourceOrders.variableTable_lookup,
      ``SourceCountingReduction.EncodedActualSourceOrders.reversals_lookup,
      ``SourceCountingReduction.EncodedActualSourceOrders.variableTable_eq,
      ``SourceCountingReduction.EncodedActualSourceOrders.reversals_eq] do
    let axs ← collectAxioms name
    let unexpected := axs.filter fun ax => !allowed.contains ax
    unless unexpected.isEmpty do
      throwError "Unexpected axioms for {name}: {unexpected}"
  logInfo "Executable source-order inventory passed (38)."
