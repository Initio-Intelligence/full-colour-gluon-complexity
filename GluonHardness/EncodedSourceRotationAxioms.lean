import GluonHardness.EncodedSourceRotation
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``SourceCountingReduction.EncodedDrawingEndpoints.point,
      ``SourceCountingReduction.EncodedDrawingEndpoints.unit,
      ``SourceCountingReduction.EncodedDrawingEndpoints.segment,
      ``SourceCountingReduction.EncodedDrawingEndpoints.ends,
      ``SourceCountingReduction.EncodedDrawingEndpoints.routeEndpoint,
      ``SourceCountingReduction.EncodedDrawingEndpoints.endpoint,
      ``SourceCountingReduction.EncodedDrawingEndpoints.coordinates,
      ``SourceCountingReduction.EncodedDrawingEndpoints.compile,
      ``SourceCountingReduction.EncodedDrawingEndpoints.pairEncoding,
      ``SourceCountingReduction.EncodedDrawingEndpoints.inputEncoding,
      ``SourceCountingReduction.EncodedDrawingEndpoints.point_polytime,
      ``SourceCountingReduction.EncodedDrawingEndpoints.unit_polytime,
      ``SourceCountingReduction.EncodedDrawingEndpoints.segment_polytime,
      ``SourceCountingReduction.EncodedDrawingEndpoints.ends_polytime,
      ``SourceCountingReduction.EncodedDrawingEndpoints.routeEndpoint_polytime,
      ``SourceCountingReduction.EncodedDrawingEndpoints.endpoint_polytime,
      ``SourceCountingReduction.EncodedDrawingEndpoints.coordinates_polytime,
      ``SourceCountingReduction.EncodedDrawingEndpoints.compile_polytime,
      ``SourceCountingReduction.DrawingEndpointCoordinates.raw_selected,
      ``SourceCountingReduction.DrawingEndpointCoordinates.point_grid,
      ``SourceCountingReduction.DrawingEndpointCoordinates.segment_grid,
      ``SourceCountingReduction.DrawingEndpointCoordinates.segment_source,
      ``SourceCountingReduction.DrawingEndpointCoordinates.endpoint_code,
      ``SourceCountingReduction.DrawingEndpointTable.numericEquiv,
      ``SourceCountingReduction.DrawingEndpointTable.indexSubset,
      ``SourceCountingReduction.DrawingEndpointTable.indexSelected,
      ``SourceCountingReduction.DrawingEndpointTable.coordinateEquiv,
      ``SourceCountingReduction.DrawingEndpointTable.coordinate_rotation,
      ``SourceCountingReduction.DrawingEndpointTable.coordinates_length,
      ``SourceCountingReduction.DrawingEndpointTable.coordinates_lookup,
      ``SourceCountingReduction.DrawingEndpointTable.compile_lookup,
      ``SourceCountingReduction.EncodedSourceRotation.compile,
      ``SourceCountingReduction.EncodedSourceRotation.compile_polytime,
      ``SourceCountingReduction.EncodedSourceRotation.compile_length,
      ``SourceCountingReduction.EncodedSourceRotation.compile_lookup] do
    let axs ← collectAxioms name
    let unexpected := axs.filter fun ax => !allowed.contains ax
    unless unexpected.isEmpty do
      throwError "Unexpected axioms for {name}: {unexpected}"
  logInfo "Executable source rotation inventory passed (35)."
