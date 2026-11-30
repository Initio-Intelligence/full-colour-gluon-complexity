import GluonHardness.EncodedCountingGlobalRotationCuts
import Lean.Util.CollectAxioms
open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``EncodedCountingGlobalRotationCuts.input_flip_number,
      ``EncodedCountingGlobalRotationCuts.front_number,
      ``EncodedCountingGlobalRotationCuts.flipped_front_number,
      ``EncodedCountingGlobalRotationCuts.back_number,
      ``EncodedCountingGlobalRotationCuts.front_eq,
      ``EncodedCountingGlobalRotationCuts.back_eq,
      ``EncodedCountingGlobalRotationCuts.cutCode_eq] do
    let axs ← collectAxioms name
    unless (axs.filter fun ax=>!allowed.contains ax).isEmpty do
      throwError "Unexpected axioms {name}: {axs}"
  logInfo "Actual cut code inventory passed (7)."
