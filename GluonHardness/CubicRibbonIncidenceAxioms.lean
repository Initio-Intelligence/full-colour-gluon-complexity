import GluonHardness.CubicRibbonIncidenceRegularizer
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [
      ``VariableSubdivision.CubicRibbonIncidence.fiber,
      ``VariableSubdivision.CubicRibbonIncidence.mem_fiber,
      ``VariableSubdivision.CubicRibbonIncidence.label_step,
      ``VariableSubdivision.CubicRibbonIncidence.fiber_cycle,
      ``VariableSubdivision.CubicRibbonIncidence.anchor,
      ``VariableSubdivision.CubicRibbonIncidence.anchor_label,
      ``VariableSubdivision.CubicRibbonIncidence.slot,
      ``VariableSubdivision.CubicRibbonIncidence.slot_label,
      ``VariableSubdivision.CubicRibbonIncidence.slot_injective,
      ``VariableSubdivision.CubicRibbonIncidence.slot_surjective,
      ``VariableSubdivision.CubicRibbonIncidence.incidence,
      ``VariableSubdivision.CubicRibbonIncidence.incidence_vertex,
      ``VariableSubdivision.CubicRibbonIncidence.slot_next,
      ``VariableSubdivision.CubicRibbonIncidence.rotation_eq,
      ``VariableSubdivision.CubicRibbonIncidence.incidence_left,
      ``VariableSubdivision.CubicRibbonIncidence.incidence_right,
      ``VariableSubdivision.CubicRibbonIncidence.genus_zero,
      ``SourceCountingReduction.CubicRegularizerRibbon.list_sum_get,
      ``SourceCountingReduction.CubicRegularizerRibbon.fiber_card_degree,
      ``SourceCountingReduction.CubicRegularizerRibbon.cubicIncidence,
      ``SourceCountingReduction.CubicRegularizerRibbon.cubicIncidence_left,
      ``SourceCountingReduction.CubicRegularizerRibbon.cubicIncidence_right,
      ``SourceCountingReduction.CubicRegularizerRibbon.cubicIncidence_genus_zero,
      ``SourceCountingReduction.CubicRegularizerRibbon.regularizedIncidence,
      ``SourceCountingReduction.CubicRegularizerRibbon.regularizedIncidence_left,
      ``SourceCountingReduction.CubicRegularizerRibbon.regularizedIncidence_right,
      ``SourceCountingReduction.CubicRegularizerRibbon.regularizedIncidence_genus_zero] do
    let axs ← collectAxioms name
    let unexpected := axs.filter fun ax => !allowed.contains ax
    unless unexpected.isEmpty do
      throwError "Unexpected axioms for {name}: {unexpected}"
  logInfo "Cubic incidence declaration inventory passed (27)."
