import GluonHardness.EncodedClauseRibbonCorrect
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [
      ``SourceCountingReduction.EncodedClauseRibbon.localEncoding,
      ``SourceCountingReduction.EncodedClauseRibbon.encoding,
      ``SourceCountingReduction.EncodedClauseRibbon.fan,
      ``SourceCountingReduction.EncodedClauseRibbon.compile,
      ``SourceCountingReduction.EncodedClauseRibbon.inputEncoding,
      ``SourceCountingReduction.EncodedClauseRibbon.localEncoding_polytime,
      ``SourceCountingReduction.EncodedClauseRibbon.encoding_polytime,
      ``SourceCountingReduction.EncodedClauseRibbon.fan_polytime,
      ``SourceCountingReduction.EncodedClauseRibbon.compile_polytime,
      ``SourceCountingReduction.EncodedClauseRibbon.rawIndex,
      ``SourceCountingReduction.EncodedClauseRibbon.rawIndex_val,
      ``SourceCountingReduction.EncodedClauseRibbon.localEncoding_ofFn,
      ``SourceCountingReduction.EncodedClauseRibbon.map_range_ofFn,
      ``SourceCountingReduction.EncodedClauseRibbon.encoding_flatten,
      ``SourceCountingReduction.EncodedClauseRibbon.encoding_length,
      ``SourceCountingReduction.EncodedClauseRibbon.encoding_lookup,
      ``SourceCountingReduction.EncodedClauseRibbon.encoding_ofFn,
      ``SourceCountingReduction.EncodedClauseRibbon.encoding_nodup,
      ``SourceCountingReduction.EncodedClauseRibbon.encoding_index,
      ``SourceCountingReduction.EncodedClauseRibbon.fan_eq,
      ``SourceCountingReduction.EncodedClauseRibbon.compile_length,
      ``SourceCountingReduction.EncodedClauseRibbon.compile_lookup,
      ``SourceCountingReduction.EncodedClauseRibbon.compile_eq] do
    let axs ← collectAxioms name
    let unexpected := axs.filter fun ax => !allowed.contains ax
    unless unexpected.isEmpty do
      throwError "Unexpected axioms for {name}: {unexpected}"
  logInfo "Executable clause expansion inventory passed (23)."
