import GluonHardness.CountingGlobalScoreCount
import Lean.Util.CollectAxioms
open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``CountingGlobalScoreCount.bonus_eq, ``CountingGlobalScoreCount.target_iff,
      ``CountingGlobalScoreCount.scoreCount, ``CountingGlobalScoreCount.count_eq_card,
      ``CountingGlobalScoreCount.count_eq_sample, ``CountingGlobalScoreCount.recover_correct] do
    let axs ← collectAxioms name
    unless (axs.filter fun ax => !allowed.contains ax).isEmpty do
      throwError "Unexpected axioms {name}: {axs}"
  logInfo "Global score count inventory passed (6)."
