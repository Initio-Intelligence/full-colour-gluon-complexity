import GluonHardness.EncodedFirstReturn
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``SourceCountingReduction.EncodedFirstReturn.step,
      ``SourceCountingReduction.EncodedFirstReturn.walk,
      ``SourceCountingReduction.EncodedFirstReturn.scan,
      ``SourceCountingReduction.EncodedFirstReturn.next,
      ``SourceCountingReduction.EncodedFirstReturn.walk_bound,
      ``SourceCountingReduction.EncodedFirstReturn.walkEncoding,
      ``SourceCountingReduction.EncodedFirstReturn.scanEncoding,
      ``SourceCountingReduction.EncodedFirstReturn.step_polytime,
      ``SourceCountingReduction.EncodedFirstReturn.walk_polytime,
      ``SourceCountingReduction.EncodedFirstReturn.scan_polytime,
      ``SourceCountingReduction.EncodedFirstReturn.next_polytime,
      ``SourceCountingReduction.EncodedFirstReturn.step_eq,
      ``SourceCountingReduction.EncodedFirstReturn.walk_eq,
      ``SourceCountingReduction.EncodedFirstReturn.scan_eq,
      ``SourceCountingReduction.EncodedFirstReturn.next_eq,
      ``SourceCountingReduction.EncodedFirstReturn.time_le_card,
      ``SourceCountingReduction.EncodedFirstReturn.next_card_eq,
      ``SourceCountingReduction.EncodedFirstReturn.compile,
      ``SourceCountingReduction.EncodedFirstReturn.compile_polytime] do
    let axs ← collectAxioms name
    let unexpected := axs.filter fun ax => !allowed.contains ax
    unless unexpected.isEmpty do
      throwError "Unexpected axioms for {name}: {unexpected}"
  logInfo "EncodedFirstReturn axiom allowlist passed (19 declarations)."
