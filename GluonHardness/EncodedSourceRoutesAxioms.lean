import GluonHardness.EncodedSourceRoutes
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [
      ``SourceCountingReduction.EncodedSourceRoutes.size,
      ``SourceCountingReduction.EncodedSourceRoutes.budget,
      ``SourceCountingReduction.EncodedSourceRoutes.gridBound,
      ``SourceCountingReduction.EncodedSourceRoutes.graph,
      ``SourceCountingReduction.EncodedSourceRoutes.drawing,
      ``SourceCountingReduction.EncodedSourceRoutes.boundedRoutes,
      ``SourceCountingReduction.EncodedSourceRoutes.routes,
      ``SourceCountingReduction.EncodedSourceRoutes.withRoutes,
      ``SourceCountingReduction.EncodedSourceRoutes.wire_bound,
      ``SourceCountingReduction.EncodedSourceRoutes.route_wire_bound,
      ``SourceCountingReduction.EncodedSourceRoutes.subdivide_eq,
      ``SourceCountingReduction.EncodedSourceRoutes.routes_length,
      ``SourceCountingReduction.EncodedSourceRoutes.routes_lookup,
      ``SourceCountingReduction.EncodedSourceRoutes.grid_fits,
      ``SourceCountingReduction.EncodedSourceRoutes.withRoutes_source,
      ``SourceCountingReduction.EncodedSourceRoutes.size_polytime,
      ``SourceCountingReduction.EncodedSourceRoutes.budget_polytime,
      ``SourceCountingReduction.EncodedSourceRoutes.gridBound_polytime,
      ``SourceCountingReduction.EncodedSourceRoutes.graph_polytime,
      ``SourceCountingReduction.EncodedSourceRoutes.drawing_polytime,
      ``SourceCountingReduction.EncodedSourceRoutes.boundedEncoding,
      ``SourceCountingReduction.EncodedSourceRoutes.boundedRoutes_polytime,
      ``SourceCountingReduction.EncodedSourceRoutes.routes_polytime,
      ``SourceCountingReduction.EncodedSourceRoutes.withRoutes_polytime] do
    let axs ← collectAxioms name
    let unexpected := axs.filter fun ax => !allowed.contains ax
    unless unexpected.isEmpty do
      throwError "Unexpected axioms for {name}: {unexpected}"
  logInfo "Executable actual-source routes inventory passed (24)."
