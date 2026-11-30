import GluonHardness.DrawingSubdivisionEdges
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``SourceCountingReduction.DrawingUnitRoutes.route,
      ``SourceCountingReduction.DrawingUnitRoutes.support_route,
      ``SourceCountingReduction.DrawingUnitRoutes.route_nodup,
      ``SourceCountingReduction.DrawingUnitRoutes.route_unit,
      ``SourceCountingReduction.DrawingUnitRoutes.route_endpoints,
      ``SourceCountingReduction.DrawingUnitRoutes.mem_route_iff,
      ``SourceCountingReduction.DrawingUnitRoutes.route_bounds,
      ``SourceCountingReduction.DrawingUnitRoutes.interior_ne_endpoints,
      ``SourceCountingReduction.DrawingUnitRoutes.interior_not_vertex,
      ``SourceCountingReduction.DrawingUnitRoutes.interior_route_unique,
      ``SourceCountingReduction.DrawingUnitRoutes.interior_position_unique,
      ``SourceCountingReduction.DrawingUnitRoutes.segment_route_unique,
      ``SourceCountingReduction.DrawingUnitRoutes.directions_ne,
      ``SourceCountingReduction.DrawingSubdivisionVertices.Internal,
      ``SourceCountingReduction.DrawingSubdivisionVertices.Vertex,
      ``SourceCountingReduction.DrawingSubdivisionVertices.point,
      ``SourceCountingReduction.DrawingSubdivisionVertices.point_injective,
      ``SourceCountingReduction.DrawingSubdivisionVertices.vertexEquiv,
      ``SourceCountingReduction.DrawingSubdivisionVertices.source_mem_range,
      ``SourceCountingReduction.DrawingSubdivisionVertices.route_mem_range,
      ``SourceCountingReduction.DrawingSubdivisionVertices.mem_range_iff,
      ``SourceCountingReduction.DrawingSubdivisionEdges.Edge,
      ``SourceCountingReduction.DrawingSubdivisionEdges.endpoints,
      ``SourceCountingReduction.DrawingSubdivisionEdges.endpoints_mem,
      ``SourceCountingReduction.DrawingSubdivisionEdges.endpoints_unit,
      ``SourceCountingReduction.DrawingSubdivisionEdges.endpoints_unique,
      ``SourceCountingReduction.DrawingSubdivisionEdges.endpoints_injective] do
    let axs ← collectAxioms name
    let unexpected := axs.filter fun ax => !allowed.contains ax
    unless unexpected.isEmpty do
      throwError "Unexpected axioms for {name}: {unexpected}"
  logInfo "Drawing subdivision axiom allowlist passed (27 declarations)."
