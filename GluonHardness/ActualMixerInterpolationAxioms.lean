import GluonHardness.ActualMixerInterpolationSemantics
import Lean.Util.CollectAxioms
open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``SourceCountingReduction.ActualMixerInterpolation.Input,
      ``SourceCountingReduction.ActualMixerInterpolation.inputEncoding,
      ``SourceCountingReduction.ActualMixerInterpolation.node,
      ``SourceCountingReduction.ActualMixerInterpolation.normalizer,
      ``SourceCountingReduction.ActualMixerInterpolation.sample,
      ``SourceCountingReduction.ActualMixerInterpolation.samples,
      ``SourceCountingReduction.ActualMixerInterpolation.recover,
      ``SourceCountingReduction.ActualMixerInterpolation.divide,
      ``SourceCountingReduction.ActualMixerInterpolation.divideNat,
      ``SourceCountingReduction.ActualMixerInterpolation.recoverNat,
      ``SourceCountingReduction.ActualMixerInterpolation.node_polytime,
      ``SourceCountingReduction.ActualMixerInterpolation.normalizer_polytime,
      ``SourceCountingReduction.ActualMixerInterpolation.sample_polytime,
      ``SourceCountingReduction.ActualMixerInterpolation.samples_polytime,
      ``SourceCountingReduction.ActualMixerInterpolation.recover_polytime,
      ``SourceCountingReduction.ActualMixerInterpolation.divide_polytime,
      ``SourceCountingReduction.ActualMixerInterpolation.divideNat_polytime,
      ``SourceCountingReduction.ActualMixerInterpolation.recoverNat_polytime,
      ``SourceCountingReduction.ActualMixerInterpolation.node_value,
      ``SourceCountingReduction.ActualMixerInterpolation.normalizer_pos,
      ``SourceCountingReduction.ActualMixerInterpolation.normalizer_value,
      ``SourceCountingReduction.ActualMixerInterpolation.node_injective,
      ``SourceCountingReduction.ActualMixerInterpolation.samples_ofFn,
      ``SourceCountingReduction.ActualMixerInterpolation.recover_valid,
      ``SourceCountingReduction.ActualMixerInterpolation.sample_value,
      ``SourceCountingReduction.ActualMixerInterpolation.recover_correct,
      ``SourceCountingReduction.ActualMixerInterpolation.recover_ofFn,
      ``SourceCountingReduction.ActualMixerInterpolation.recover_mixer_top,
      ``SourceCountingReduction.ActualMixerInterpolation.divide_value,
      ``SourceCountingReduction.ActualMixerInterpolation.divideNat_correct,
      ``SourceCountingReduction.ActualMixerInterpolation.recoverNat_correct] do
    let axs ← collectAxioms name
    unless (axs.filter fun ax => !allowed.contains ax).isEmpty do
      throwError "Unexpected axioms for {name}: {axs}"
  logInfo "Actual mixer interpolation strict inventory passed (31)."
