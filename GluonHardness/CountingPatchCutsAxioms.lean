import GluonHardness.CountingLongEdgeLabels
import GluonHardness.CountingLongEdgePorts
import GluonHardness.CountingFourCuts
import GluonHardness.CountingFirstReturnEmbedding
import GluonHardness.CountingWheelCuts
import GluonHardness.CountingLongEdgeCuts
import Lean.Util.CollectAxioms
open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``CountingLongEdgeLabels.Vertex,
      ``CountingLongEdgeLabels.chainPort,
      ``CountingLongEdgeLabels.terminalLabel,
      ``CountingLongEdgeLabels.stripLabel,
      ``CountingLongEdgeLabels.stripDartLabel,
      ``CountingLongEdgeLabels.leftLabel,
      ``CountingLongEdgeLabels.label,
      ``CountingLongEdgeLabels.strip_terminal,
      ``CountingLongEdgeLabels.strip_input,
      ``CountingLongEdgeLabels.strip_input_flip,
      ``CountingLongEdgeLabels.strip_output,
      ``CountingLongEdgeLabels.strip_output_flip,
      ``CountingLongEdgeLabels.strip_invariant,
      ``CountingLongEdgeLabels.strip_mirror_invariant,
      ``CountingLongEdgeLabels.chain_invariant,
      ``CountingLongEdgeLabels.left_invariant,
      ``CountingLongEdgeLabels.invariant,
      ``CountingLongEdgeLabels.newVertex,
      ``CountingLongEdgeLabels.stripLabel_new,
      ``CountingLongEdgeLabels.includeStrip,
      ``CountingLongEdgeLabels.label_includeStrip,
      ``CountingLongEdgeLabels.surjective,
      ``CountingLongEdgeLabels.sameCycle,
      ``CountingLongEdgePorts.baseRotation,
      ``CountingLongEdgePorts.baseFace,
      ``CountingLongEdgePorts.front,
      ``CountingLongEdgePorts.back,
      ``CountingLongEdgePorts.cut,
      ``CountingLongEdgePorts.codeVertex,
      ``CountingLongEdgePorts.flip_involutive,
      ``CountingLongEdgePorts.front_label,
      ``CountingLongEdgePorts.back_label,
      ``CountingLongEdgePorts.cut_label,
      ``CountingLongEdgePorts.cut_injective,
      ``CountingLongEdgePorts.front_sameFace,
      ``CountingLongEdgePorts.cut_sameFace,
      ``CountingLongEdgePorts.cut_step_zero,
      ``CountingLongEdgePorts.cut_step_two,
      ``CountingFourCuts.cycle,
      ``CountingFourCuts.classify,
      ``CountingFourCuts.cuts,
      ``CountingFourCuts.enumeration,
      ``CountingFourCuts.enumeration_val,
      ``CountingFourCuts.numbered,
      ``CountingFourCuts.numbered_step,
      ``CountingFourCuts.numbered_cycle,
      ``CountingFirstReturnEmbedding.power_map,
      ``CountingFirstReturnEmbedding.selectedMap,
      ``CountingFirstReturnEmbedding.restrict_map,
      ``CountingWheelCuts.cut,
      ``CountingWheelCuts.face,
      ``CountingWheelCuts.cut_injective,
      ``CountingWheelCuts.cut_label,
      ``CountingWheelCuts.face_cut,
      ``CountingWheelCuts.cuts,
      ``CountingWheelCuts.enumeration,
      ``CountingWheelCuts.enumeration_val,
      ``CountingWheelCuts.restrict_cut,
      ``CountingLongEdgeCuts.cuts,
      ``CountingLongEdgeCuts.enumeration,
      ``CountingLongEdgeCuts.numbered_cycle,
      ``CountingLongEdgeCuts.restrict_cut] do
    let axs ← collectAxioms name
    unless (axs.filter fun ax=>!allowed.contains ax).isEmpty do
      throwError "Unexpected axioms {name}: {axs}"
  logInfo "Counting patch cut inventory passed (62)."
