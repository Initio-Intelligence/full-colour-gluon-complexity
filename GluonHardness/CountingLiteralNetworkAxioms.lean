import GluonHardness.CountingLiteralNetwork
import Lean.Util.CollectAxioms
open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``CountingLiteralNetwork.count, ``CountingLiteralNetwork.Pieces,
      ``CountingLiteralNetwork.Fiber, ``CountingLiteralNetwork.fiber_card,
      ``CountingLiteralNetwork.count_eq_sample, ``CountingLiteralNetwork.fiber_card_sample] do
    let axs ← collectAxioms name
    unless (axs.filter fun ax => !allowed.contains ax).isEmpty do
      throwError "Unexpected axioms {name}: {axs}"
  logInfo "Literal network inventory passed (6)."
