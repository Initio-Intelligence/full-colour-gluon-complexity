import GluonHardness.EncodedCNFPhysicalInput
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [
      ``SourceCountingReduction.EncodedPlanarCubicInput.Input,
      ``SourceCountingReduction.EncodedPlanarCubicInput.inputEncoding,
      ``SourceCountingReduction.EncodedPlanarCubicInput.rotationInput,
      ``SourceCountingReduction.EncodedPlanarCubicInput.incidenceInput,
      ``SourceCountingReduction.EncodedPlanarCubicInput.compile,
      ``SourceCountingReduction.EncodedPlanarCubicInput.rotationInput_polytime,
      ``SourceCountingReduction.EncodedPlanarCubicInput.incidenceInput_polytime,
      ``SourceCountingReduction.EncodedPlanarCubicInput.compile_polytime,
      ``SourceCountingReduction.EncodedPlanarCubicInput.decide,
      ``SourceCountingReduction.EncodedPlanarCubicInput.decide_polytime,
      ``SourceCountingReduction.EncodedPlanarCubicInput.outputIncidence,
      ``SourceCountingReduction.EncodedPlanarCubicInput.output_genus_zero,
      ``SourceCountingReduction.EncodedPlanarCubicInput.output_left,
      ``SourceCountingReduction.EncodedPlanarCubicInput.output_right,
      ``SourceCountingReduction.EncodedPlanarCubicInput.compile_eq_input,
      ``SourceCountingReduction.EncodedPlanarCubicInput.threshold_preserved,
      ``SourceCountingReduction.EncodedPlanarCubicInput.decision_correct,
      ``SourceCountingReduction.EncodedPlanarCubicInput.zero_threshold,
      ``SourceCountingReduction.EncodedPlanarCubicInput.decide_correct,
      ``SourceCountingReduction.EncodedCNFPhysicalInput.Input,
      ``SourceCountingReduction.EncodedCNFPhysicalInput.inputEncoding,
      ``SourceCountingReduction.EncodedCNFPhysicalInput.base,
      ``SourceCountingReduction.EncodedCNFPhysicalInput.compile,
      ``SourceCountingReduction.EncodedCNFPhysicalInput.decide,
      ``SourceCountingReduction.EncodedCNFPhysicalInput.base_polytime,
      ``SourceCountingReduction.EncodedCNFPhysicalInput.compile_polytime,
      ``SourceCountingReduction.EncodedCNFPhysicalInput.decide_polytime,
      ``SourceCountingReduction.EncodedCNFPhysicalInput.decide_correct] do
    let axs ← collectAxioms name
    let unexpected := axs.filter fun ax => !allowed.contains ax
    unless unexpected.isEmpty do
      throwError "Unexpected axioms for {name}: {unexpected}"
  logInfo "Supplied-table CNF physical composition inventory passed (28)."
