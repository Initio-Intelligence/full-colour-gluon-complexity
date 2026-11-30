import GluonHardness.CountingWheelCardinality
import GluonHardness.CountingWheelGraph
import Lean.Util.CollectAxioms
open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``CountingWheelLocal.triangle,
      ``CountingWheelLocal.score,
      ``CountingWheelLocal.DistinctCorners,
      ``CountingWheelLocal.triangle_nonneg,
      ``CountingWheelLocal.triangle_zero_iff,
      ``CountingWheelLocal.triangle_selected,
      ``CountingWheelLocal.score_bound,
      ``CountingWheelLocal.score_max_iff,
      ``CountingWheelLocal.max_port_eq_iff,
      ``CountingWheelLocal.SelectedPattern,
      ``CountingWheelLocal.UnselectedPattern,
      ``CountingWheelLocal.selected_pattern_iff,
      ``CountingWheelLocal.unselected_pattern_iff,
      ``CountingWheelLocal.SelectedData,
      ``CountingWheelLocal.selectedEquiv,
      ``CountingWheelLocal.unselectedEquiv,
      ``CountingWheelLocal.selected_card,
      ``CountingWheelLocal.unselected_card,
      ``CountingWheelLocal.selected_card_64,
      ``CountingWheelLocal.unselected_card_64,
      ``CountingWheelGraph.leftTable,
      ``CountingWheelGraph.rightTable,
      ``CountingWheelGraph.classes,
      ``CountingWheelGraph.graph,
      ``CountingWheelGraph.weights,
      ``CountingWheelGraph.score_eq,
      ``CountingWheelGraph.nextTable,
      ``CountingWheelGraph.prevTable,
      ``CountingWheelGraph.rotation,
      ``CountingWheelGraph.vertexLabel,
      ``CountingWheelGraph.vertexRep,
      ``CountingWheelGraph.vertexDistance,
      ``CountingWheelGraph.faceLabel,
      ``CountingWheelGraph.faceRep,
      ``CountingWheelGraph.faceDistance,
      ``CountingWheelGraph.parent,
      ``CountingWheelGraph.distance,
      ``CountingWheelGraph.vertex_cycles,
      ``CountingWheelGraph.face_cycles,
      ``CountingWheelGraph.connected,
      ``CountingWheelGraph.genus_zero,
      ``CountingWheelGraph.rotation_vertex_iff,
      ``CountingWheelGraph.ribbon,
      ``CountingWheelGraph.outerWalk,
      ``CountingWheelGraph.outerNext,
      ``CountingWheelGraph.outer_walk,
      ``CountingWheelGraph.outer_vertices,
      ``CountingWheelGraph.outer_injective,
      ``CountingWheelGraph.outer_face] do
    let axs ← collectAxioms name
    unless (axs.filter fun ax => !allowed.contains ax).isEmpty do
      throwError "Unexpected axioms for {name}: {axs}"
  logInfo "Counting wheel strict inventory passed (49)."
