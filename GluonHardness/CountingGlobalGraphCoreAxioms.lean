import GluonHardness.CountingStripTerminals
import GluonHardness.CountingGlobalGraphCore
import GluonHardness.CountingGlobalGraphTerminals
import Lean.Util.CollectAxioms
open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``CountingStripTerminals.terminal,
      ``CountingStripTerminals.interior,
      ``CountingStripTerminals.split,
      ``CountingStripTerminals.join,
      ``CountingStripTerminals.join_split,
      ``CountingStripTerminals.split_join,
      ``CountingStripTerminals.equivalence,
      ``CountingStripTerminals.strip_size,
      ``CountingStripTerminals.stripEquiv,
      ``CountingGlobalGraphCore.Vertex,
      ``CountingGlobalGraphCore.Edge,
      ``CountingGlobalGraphCore.portSide,
      ``CountingGlobalGraphCore.wheelPort,
      ``CountingGlobalGraphCore.chainPort,
      ``CountingGlobalGraphCore.terminalLabel,
      ``CountingGlobalGraphCore.stripLabel,
      ``CountingGlobalGraphCore.chainClass,
      ``CountingGlobalGraphCore.left,
      ``CountingGlobalGraphCore.right,
      ``CountingGlobalGraphCore.edgeClass,
      ``CountingGlobalGraphCore.vertexCount,
      ``CountingGlobalGraphCore.edgeCount,
      ``CountingGlobalGraphCore.vertexEnumeration,
      ``CountingGlobalGraphCore.edgeEnumeration,
      ``CountingGlobalGraphCore.graph,
      ``CountingGlobalGraphCore.classes,
      ``CountingGlobalGraphTerminals.terminalVertex,
      ``CountingGlobalGraphTerminals.terminal_split,
      ``CountingGlobalGraphTerminals.input_left_vertex,
      ``CountingGlobalGraphTerminals.input_right_vertex,
      ``CountingGlobalGraphTerminals.output_left_vertex,
      ``CountingGlobalGraphTerminals.output_right_vertex,
      ``CountingGlobalGraphTerminals.strip_terminal,
      ``CountingGlobalGraphTerminals.strip_interior] do
    let axs ← collectAxioms name
    unless (axs.filter fun ax=>!allowed.contains ax).isEmpty do
      throwError "Unexpected axioms {name}: {axs}"
  logInfo "Global counting graph core inventory passed (34)."
