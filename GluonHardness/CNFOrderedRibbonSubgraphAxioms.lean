import GluonHardness.CNFOrderedRibbonSubgraph
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [
      ``SourceCountingReduction.CNFOrderedRibbon.selectedEdges,
      ``SourceCountingReduction.CNFOrderedRibbon.mem_selectedEdges,
      ``SourceCountingReduction.CNFOrderedRibbon.dartEnumeration_pair,
      ``SourceCountingReduction.CNFOrderedRibbon.vertexRep_selected,
      ``SourceCountingReduction.CNFOrderedRibbon.selectedLabel,
      ``SourceCountingReduction.CNFOrderedRibbon.selectedGraph,
      ``SourceCountingReduction.CNFOrderedRibbon.selectedLabel_surjective,
      ``SourceCountingReduction.CNFOrderedRibbon.selectedLabel_sameCycle,
      ``SourceCountingReduction.CNFOrderedRibbon.selectedRibbon,
      ``SourceCountingReduction.CNFOrderedRibbon.selectedRibbonOfIncidence,
      ``SourceCountingReduction.CNFOrderedRibbon.selectedGraph_left,
      ``SourceCountingReduction.CNFOrderedRibbon.selectedGraph_right] do
    let axs ← collectAxioms name
    let unexpected := axs.filter fun ax => !allowed.contains ax
    unless unexpected.isEmpty do
      throwError "Unexpected axioms for {name}: {unexpected}"
  logInfo "Selected ordered-CNF ribbon declaration inventory passed (12)."
