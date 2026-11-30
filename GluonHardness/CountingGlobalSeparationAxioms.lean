import GluonHardness.CountingGlobalSeparation
import Lean.Util.CollectAxioms
open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``CountingGlobalSeparation.baseline,
      ``CountingGlobalSeparation.base,
      ``CountingGlobalSeparation.score,
      ``CountingGlobalSeparation.base_bound,
      ``CountingGlobalSeparation.base_max_iff,
      ``CountingGlobalSeparation.target_iff] do
    let axs ← collectAxioms name
    unless (axs.filter fun ax => !allowed.contains ax).isEmpty do
      throwError "Unexpected axioms for {name}: {axs}"
  logInfo "Global counting score separation inventory passed (6)."
