import GluonHardness.EncodedRegularizerRotationRuntime
import GluonHardness.EncodedRegularizerRotationSemantics
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [
      ``SourceCountingReduction.EncodedRegularizerRotation.Input,
      ``SourceCountingReduction.EncodedRegularizerRotation.State,
      ``SourceCountingReduction.EncodedRegularizerRotation.tileNext,
      ``SourceCountingReduction.EncodedRegularizerRotation.attachNext,
      ``SourceCountingReduction.EncodedRegularizerRotation.attachTable,
      ``SourceCountingReduction.EncodedRegularizerRotation.graphPrefix,
      ``SourceCountingReduction.EncodedRegularizerRotation.step,
      ``SourceCountingReduction.EncodedRegularizerRotation.state,
      ``SourceCountingReduction.EncodedRegularizerRotation.compile,
      ``SourceCountingReduction.EncodedRegularizerRotation.graphPrefix_length,
      ``SourceCountingReduction.EncodedRegularizerRotation.representative_le,
      ``SourceCountingReduction.EncodedRegularizerRotation.tileNext_bound,
      ``SourceCountingReduction.EncodedRegularizerRotation.attachNext_bound,
      ``SourceCountingReduction.EncodedRegularizerRotation.attachTable_length,
      ``SourceCountingReduction.EncodedRegularizerRotation.state_index,
      ``SourceCountingReduction.EncodedRegularizerRotation.state_length_bound,
      ``SourceCountingReduction.EncodedRegularizerRotation.state_entries_bound,
      ``SourceCountingReduction.CubicRegularizerRibbon.appendRibbonAt,
      ``SourceCountingReduction.CubicRegularizerRibbon.code_old,
      ``SourceCountingReduction.CubicRegularizerRibbon.code_new,
      ``SourceCountingReduction.CubicRegularizerRibbon.tile_code,
      ``SourceCountingReduction.CubicRegularizerRibbon.standard_rotation_lookup,
      ``SourceCountingReduction.CubicRegularizerRibbon.appendDarts,
      ``SourceCountingReduction.CubicRegularizerRibbon.appendDarts_code,
      ``SourceCountingReduction.CubicRegularizerRibbon.append_rotation_commutes,
      ``SourceCountingReduction.CubicRegularizerRibbon.append_table_lookup,
      ``SourceCountingReduction.EncodedRegularizerRotationRuntime.inputEncoding,
      ``SourceCountingReduction.EncodedRegularizerRotationRuntime.stateEncoding,
      ``SourceCountingReduction.EncodedRegularizerRotationRuntime.attachNext_polytime,
      ``SourceCountingReduction.EncodedRegularizerRotationRuntime.attachTable_polytime,
      ``SourceCountingReduction.EncodedRegularizerRotationRuntime.graphPrefix_polytime,
      ``SourceCountingReduction.EncodedRegularizerRotationRuntime.step_polytime,
      ``SourceCountingReduction.EncodedRegularizerRotationRuntime.fuel,
      ``SourceCountingReduction.EncodedRegularizerRotationRuntime.entryBound,
      ``SourceCountingReduction.EncodedRegularizerRotationRuntime.lengthBound,
      ``SourceCountingReduction.EncodedRegularizerRotationRuntime.runtimeBound,
      ``SourceCountingReduction.EncodedRegularizerRotationRuntime.runtimeBound_polybounded,
      ``SourceCountingReduction.EncodedRegularizerRotationRuntime.list_encoding_bound,
      ``SourceCountingReduction.EncodedRegularizerRotationRuntime.state_encoding_bound,
      ``SourceCountingReduction.EncodedRegularizerRotationRuntime.state_polytime,
      ``SourceCountingReduction.EncodedRegularizerRotationRuntime.compile_polytime,
      ``SourceCountingReduction.EncodedRegularizerRotationSemantics.HasTable,
      ``SourceCountingReduction.EncodedRegularizerRotationSemantics.table_congr,
      ``SourceCountingReduction.EncodedRegularizerRotationSemantics.state_succ_table,
      ``SourceCountingReduction.EncodedRegularizerRotationSemantics.state_hasTable,
      ``SourceCountingReduction.EncodedRegularizerRotationSemantics.compile_hasTable,
      ``SourceCountingReduction.EncodedRegularizerRotationSemantics.compiledRibbon,
      ``SourceCountingReduction.EncodedRegularizerRotationSemantics.compiledRibbon_lookup] do
    let axs ← collectAxioms name
    let unexpected := axs.filter fun ax => !allowed.contains ax
    unless unexpected.isEmpty do
      throwError "Unexpected axioms for {name}: {unexpected}"
  logInfo "Executable regularizer rotation declaration inventory passed (48)."
