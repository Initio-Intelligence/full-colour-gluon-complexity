import GluonHardness.ActualCountingNormalizationSemantics
import Lean.Util.CollectAxioms
open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``SourceCountingReduction.ActualCountingNormalization.Parameters,
      ``SourceCountingReduction.ActualCountingNormalization.parametersEncoding,
      ``SourceCountingReduction.ActualCountingNormalization.normalizationFactor,
      ``SourceCountingReduction.ActualCountingNormalization.Input,
      ``SourceCountingReduction.ActualCountingNormalization.inputEncoding,
      ``SourceCountingReduction.ActualCountingNormalization.recover,
      ``SourceCountingReduction.ActualCountingNormalization.normalizationFactor_polytime,
      ``SourceCountingReduction.ActualCountingNormalization.recover_polytime,
      ``SourceCountingReduction.ActualCountingNormalization.normalizationFactor_valid,
      ``SourceCountingReduction.ActualCountingNormalization.normalizationFactor_value,
      ``SourceCountingReduction.ActualCountingNormalization.normalizationFactor_pos,
      ``SourceCountingReduction.ActualCountingNormalization.recover_correct,
      ``SourceCountingReduction.ActualCountingNormalization.recover_wheel] do
    let axs ← collectAxioms name
    unless (axs.filter fun ax => !allowed.contains ax).isEmpty do
      throwError "Unexpected axioms {name}: {axs}"
  logInfo "Actual counting normalization inventory passed (13)."
