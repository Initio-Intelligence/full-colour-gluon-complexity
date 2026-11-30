import GluonHardness.EncodedCountingGlobalGraphRuntime
import GluonHardness.EncodedCountingGlobalGraphSemantics
import Lean.Util.CollectAxioms
open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [
    ``EncodedCountingGlobalGraph.Input,
    ``EncodedCountingGlobalGraph.inputEncoding,
    ``EncodedCountingGlobalGraph.Output,
    ``EncodedCountingGlobalGraph.outputEncoding,
    ``EncodedCountingGlobalGraph.wheelTable,
    ``EncodedCountingGlobalGraph.stripEdges,
    ``EncodedCountingGlobalGraph.vertices,
    ``EncodedCountingGlobalGraph.edgeCount,
    ``EncodedCountingGlobalGraph.stripVertex,
    ``EncodedCountingGlobalGraph.wheelEntry,
    ``EncodedCountingGlobalGraph.chainEntry,
    ``EncodedCountingGlobalGraph.stripEntry,
    ``EncodedCountingGlobalGraph.entry,
    ``EncodedCountingGlobalGraph.data,
    ``EncodedCountingGlobalGraph.compile,
    ``EncodedCountingGlobalGraph.stripEdges_polytime,
    ``EncodedCountingGlobalGraph.vertices_polytime,
    ``EncodedCountingGlobalGraph.edgeCount_polytime,
    ``EncodedCountingGlobalGraph.stripVertex_polytime,
    ``EncodedCountingGlobalGraph.wheelEntry_polytime,
    ``EncodedCountingGlobalGraph.chainEntry_polytime,
    ``EncodedCountingGlobalGraph.stripEntry_polytime,
    ``EncodedCountingGlobalGraph.entry_polytime,
    ``EncodedCountingGlobalGraph.data_polytime,
    ``EncodedCountingGlobalGraph.compile_polytime,
    ``EncodedCountingGlobalGraphCoordinates.vertex_wheel,
    ``EncodedCountingGlobalGraphCoordinates.vertex_chain,
    ``EncodedCountingGlobalGraphCoordinates.vertex_interior,
    ``EncodedCountingGlobalGraphCoordinates.edge_wheel,
    ``EncodedCountingGlobalGraphCoordinates.edge_chain,
    ``EncodedCountingGlobalGraphCoordinates.edge_strip,
    ``EncodedCountingGlobalGraphCoordinates.stripInterior_numeric,
    ``EncodedCountingGlobalGraphCoordinates.stripTerminal_numeric,
    ``EncodedCountingGlobalGraphCoordinates.stripVertex_eq,
    ``EncodedCountingGlobalGraphSemantics.vertices_eq,
    ``EncodedCountingGlobalGraphSemantics.edgeCount_eq,
    ``EncodedCountingGlobalGraphSemantics.chainEntry_eq,
    ``EncodedCountingGlobalGraphSemantics.wheelEntry_eq,
    ``EncodedCountingGlobalGraphSemantics.entry_eq,
    ``EncodedCountingGlobalGraphSemantics.entry_numbered,
    ``EncodedCountingGlobalGraphSemantics.data_length,
    ``EncodedCountingGlobalGraphSemantics.data_eq,
    ``EncodedCountingGlobalGraphSemantics.compile_eq,
    ``EncodedCountingGlobalGraphSemantics.edges_length,
    ``EncodedCountingGlobalGraphSemantics.classes_length,
    ``EncodedCountingGlobalGraphSemantics.edges_lookup,
    ``EncodedCountingGlobalGraphSemantics.classes_lookup,
    ``EncodedCountingGlobalGraphSemantics.endpoints_bound] do
    let axs ← collectAxioms name
    unless (axs.filter fun ax => !allowed.contains ax).isEmpty do
      throwError "Unexpected axioms {name}: {axs}"
  logInfo "Native global graph inventory passed (48)."
