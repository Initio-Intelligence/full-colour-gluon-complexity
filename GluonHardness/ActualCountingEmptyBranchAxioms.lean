import GluonHardness.ActualCountingEmptyBranch
import Lean.Util.CollectAxioms
open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``SourceCountingReduction.ActualCountingEmptyBranch.emptyCount,
      ``SourceCountingReduction.ActualCountingEmptyBranch.emptyCount_polytime,
      ``SourceCountingReduction.ActualCountingEmptyBranch.zero_count,
      ``SourceCountingReduction.ActualCountingEmptyBranch.recover,
      ``SourceCountingReduction.ActualCountingEmptyBranch.recover_polytime,
      ``SourceCountingReduction.ActualCountingEmptyBranch.recover_correct] do
    let axs ← collectAxioms name
    unless (axs.filter fun ax => !allowed.contains ax).isEmpty do
      throwError "Unexpected axioms {name}: {axs}"
  logInfo "ActualCountingEmptyBranch inventory passed (6)."
