import GluonHardness.RandomizedExactFunctionRecovery
import Lean.Util.CollectAxioms
open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``SourceCountingReduction.RandomizedExactFunctionRecovery.evaluate,
      ``SourceCountingReduction.RandomizedExactFunctionRecovery.correct_count] do
    let axs ← collectAxioms name
    unless (axs.filter fun ax => !allowed.contains ax).isEmpty do
      throwError "Unexpected axioms for {name}: {axs}"
  logInfo "Exact randomized function recovery inventory passed (2)."
