import GluonHardness.SATIncidenceRibbonSource
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [
      ``SourceCountingReduction.SATIncidenceRibbon.inverse_snd,
      ``SourceCountingReduction.SATIncidenceRibbon.restrictSnd,
      ``SourceCountingReduction.SATIncidenceRibbon.restrictSnd_step,
      ``SourceCountingReduction.SATIncidenceRibbon.restrictSnd_power,
      ``SourceCountingReduction.SATIncidenceRibbon.restrictSnd_sameCycle,
      ``SourceCountingReduction.SATIncidenceRibbon.incidence_eq,
      ``SourceCountingReduction.SATIncidenceRibbon.threeCycle_orientation,
      ``SourceCountingReduction.SATIncidenceRibbon.occurrenceAt,
      ``SourceCountingReduction.SATIncidenceRibbon.occurrenceAt_mem,
      ``SourceCountingReduction.SATIncidenceRibbon.occurrencePositionEquiv,
      ``SourceCountingReduction.SATIncidenceRibbon.occurrenceIndex,
      ``SourceCountingReduction.SATIncidenceRibbon.occurrenceIndex_lookup,
      ``SourceCountingReduction.SATIncidenceRibbon.sourceEdgeEquiv,
      ``SourceCountingReduction.SATIncidenceRibbon.sourceEdge_lookup,
      ``SourceCountingReduction.SATIncidenceRibbon.sourceVariable_mem,
      ``SourceCountingReduction.SATIncidenceRibbon.range_idxOf,
      ``SourceCountingReduction.SATIncidenceRibbon.sourceGraph_left,
      ``SourceCountingReduction.SATIncidenceRibbon.sourceGraph_right,
      ``SourceCountingReduction.SATIncidenceRibbon.sourceDartEquiv,
      ``SourceCountingReduction.SATIncidenceRibbon.extractedRotation,
      ``SourceCountingReduction.SATIncidenceRibbon.extractedLabel,
      ``SourceCountingReduction.SATIncidenceRibbon.extracted_commutes,
      ``SourceCountingReduction.SATIncidenceRibbon.extracted_sameCycle,
      ``SourceCountingReduction.SATIncidenceRibbon.label_zero,
      ``SourceCountingReduction.SATIncidenceRibbon.label_one,
      ``SourceCountingReduction.SATIncidenceRibbon.label_side,
      ``SourceCountingReduction.SATIncidenceRibbon.extracted_preserves_side,
      ``SourceCountingReduction.SATIncidenceRibbon.variableOrder,
      ``SourceCountingReduction.SATIncidenceRibbon.clauseOrder,
      ``SourceCountingReduction.SATIncidenceRibbon.variable_sameCycle,
      ``SourceCountingReduction.SATIncidenceRibbon.variable_preserves,
      ``SourceCountingReduction.SATIncidenceRibbon.clause_sameCycle,
      ``SourceCountingReduction.SATIncidenceRibbon.clause_preserves,
      ``SourceCountingReduction.SATIncidenceRibbon.extracted_incidence,
      ``SourceCountingReduction.SATIncidenceRibbon.sourceDart_flip,
      ``SourceCountingReduction.SATIncidenceRibbon.sourceDart_face,
      ``SourceCountingReduction.SATIncidenceRibbon.source_euler,
      ``SourceCountingReduction.SATIncidenceRibbon.swappedClauseOrder,
      ``SourceCountingReduction.SATIncidenceRibbon.swapped_preserves,
      ``SourceCountingReduction.SATIncidenceRibbon.localOrder,
      ``SourceCountingReduction.SATIncidenceRibbon.localOrder_step,
      ``SourceCountingReduction.SATIncidenceRibbon.localOrder_not_fixed,
      ``SourceCountingReduction.SATIncidenceRibbon.clauseReversed,
      ``SourceCountingReduction.SATIncidenceRibbon.localOrder_eq,
      ``SourceCountingReduction.SATIncidenceRibbon.clauseOrder_eq_global,
      ``SourceCountingReduction.SATIncidenceRibbon.source_order_euler,
      ``SourceCountingReduction.SATIncidenceRibbon.compilerOutput,
      ``SourceCountingReduction.SATIncidenceRibbon.actualSource_lengths,
      ``SourceCountingReduction.SATIncidenceRibbon.actualVariableOrder,
      ``SourceCountingReduction.SATIncidenceRibbon.actualClauseReversed,
      ``SourceCountingReduction.SATIncidenceRibbon.actualVariableTable,
      ``SourceCountingReduction.SATIncidenceRibbon.actualCompilerOutput] do
    let axs ← collectAxioms name
    let unexpected := axs.filter fun ax => !allowed.contains ax
    unless unexpected.isEmpty do
      throwError "Unexpected axioms for {name}: {unexpected}"
  logInfo "SAT incidence extraction inventory passed (52)."
