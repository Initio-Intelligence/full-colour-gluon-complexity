import GluonHardness.EncodedCubicIncidenceRuntime
import GluonHardness.EncodedCubicIncidenceSemantics
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [
      ``VariableSubdivision.CubicRibbonIncidence.anchoredSlot,
      ``VariableSubdivision.CubicRibbonIncidence.anchoredSlot_label,
      ``VariableSubdivision.CubicRibbonIncidence.anchoredSlot_injective,
      ``VariableSubdivision.CubicRibbonIncidence.anchoredSlot_surjective,
      ``VariableSubdivision.CubicRibbonIncidence.anchoredIncidence,
      ``VariableSubdivision.CubicRibbonIncidence.anchoredIncidence_vertex,
      ``VariableSubdivision.CubicRibbonIncidence.anchoredSlot_next,
      ``VariableSubdivision.CubicRibbonIncidence.anchored_rotation_eq,
      ``VariableSubdivision.CubicRibbonIncidence.anchored_genus_zero,
      ``SourceCountingReduction.EncodedCubicIncidence.Input,
      ``SourceCountingReduction.EncodedCubicIncidence.label,
      ``SourceCountingReduction.EncodedCubicIncidence.labels,
      ``SourceCountingReduction.EncodedCubicIncidence.representative,
      ``SourceCountingReduction.EncodedCubicIncidence.port,
      ``SourceCountingReduction.EncodedCubicIncidence.compile,
      ``SourceCountingReduction.EncodedCubicIncidenceRuntime.inputEncoding,
      ``SourceCountingReduction.EncodedCubicIncidenceRuntime.label_polytime,
      ``SourceCountingReduction.EncodedCubicIncidenceRuntime.labels_polytime,
      ``SourceCountingReduction.EncodedCubicIncidenceRuntime.representative_polytime,
      ``SourceCountingReduction.EncodedCubicIncidenceRuntime.port_polytime,
      ``SourceCountingReduction.EncodedCubicIncidenceRuntime.compile_polytime,
      ``SourceCountingReduction.EncodedCubicIncidenceSemantics.label_lookup,
      ``SourceCountingReduction.EncodedCubicIncidenceSemantics.label_mem,
      ``SourceCountingReduction.EncodedCubicIncidenceSemantics.representative_bound,
      ``SourceCountingReduction.EncodedCubicIncidenceSemantics.computedAnchor,
      ``SourceCountingReduction.EncodedCubicIncidenceSemantics.computedAnchor_code,
      ``SourceCountingReduction.EncodedCubicIncidenceSemantics.computedAnchor_label,
      ``SourceCountingReduction.EncodedCubicIncidenceSemantics.computedIncidence,
      ``SourceCountingReduction.EncodedCubicIncidenceSemantics.computedIncidence_vertex,
      ``SourceCountingReduction.EncodedCubicIncidenceSemantics.computedIncidence_rotation,
      ``SourceCountingReduction.EncodedCubicIncidenceSemantics.computedIncidence_genus_zero,
      ``SourceCountingReduction.EncodedCubicIncidenceSemantics.computedIncidence_left,
      ``SourceCountingReduction.EncodedCubicIncidenceSemantics.computedIncidence_right,
      ``SourceCountingReduction.EncodedCubicIncidenceSemantics.port_slot,
      ``SourceCountingReduction.EncodedCubicIncidenceSemantics.port_lookup,
      ``SourceCountingReduction.EncodedCubicIncidenceSemantics.compile_eq_input] do
    let axs ← collectAxioms name
    let unexpected := axs.filter fun ax => !allowed.contains ax
    unless unexpected.isEmpty do
      throwError "Unexpected axioms for {name}: {unexpected}"
  logInfo "Executable cubic incidence declaration inventory passed (36)."
