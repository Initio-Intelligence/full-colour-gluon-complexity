import GluonHardness.DrawingGridRoutes
import GluonHardness.DrawingSubdivisionAxioms
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``SourceCountingReduction.DrawingGridEdges.gridPoint,
      ``SourceCountingReduction.DrawingGridEdges.unit_steps,
      ``SourceCountingReduction.DrawingGridEdges.unitDart,
      ``SourceCountingReduction.DrawingGridEdges.unitDart_vertex,
      ``SourceCountingReduction.DrawingGridEdges.unitDart_opposite,
      ``SourceCountingReduction.DrawingGridEdges.gridVertex,
      ``SourceCountingReduction.DrawingGridEdges.gridPoint_gridVertex,
      ``SourceCountingReduction.DrawingGridRoutes.endpoints_bounds,
      ``SourceCountingReduction.DrawingGridRoutes.sourceDart,
      ``SourceCountingReduction.DrawingGridRoutes.sourceDart_left,
      ``SourceCountingReduction.DrawingGridRoutes.sourceDart_right,
      ``SourceCountingReduction.DrawingGridRoutes.dart_endpoints,
      ``SourceCountingReduction.DrawingGridRoutes.sourceEdge_injective,
      ``SourceCountingReduction.DrawingGridRoutes.sourceIndex,
      ``SourceCountingReduction.DrawingGridRoutes.sourceIndex_injective,
      ``SourceCountingReduction.DrawingGridRoutes.selectedEdges,
      ``SourceCountingReduction.DrawingGridRoutes.edgeEquiv,
      ``SourceCountingReduction.DrawingGridRoutes.selectedRibbon] do
    let axs ← collectAxioms name
    let unexpected := axs.filter fun ax => !allowed.contains ax
    unless unexpected.isEmpty do
      throwError "Unexpected axioms for {name}: {unexpected}"
  logInfo "Drawing finite-grid axiom allowlist passed (18 declarations)."
