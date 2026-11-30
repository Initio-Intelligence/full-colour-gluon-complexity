import GluonHardness.EncodedCountingGlobalRotationBase
import Lean.Util.CollectAxioms
open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``EncodedCountingGlobalRotationBase.wheel_next,
      ``EncodedCountingGlobalRotationBase.base_wheel,
      ``EncodedCountingGlobalRotationBase.base_chain,
      ``EncodedCountingGlobalRotationBase.quotient_slot,
      ``EncodedCountingGlobalRotationBase.remainder_slot,
      ``EncodedCountingGlobalRotationBase.base_left,
      ``EncodedCountingGlobalRotationBase.base_right,
      ``EncodedCountingGlobalRotationBase.base_number] do
    let axs ← collectAxioms name
    unless (axs.filter fun ax => !allowed.contains ax).isEmpty do
      throwError "Unexpected axioms {name}: {axs}"
  logInfo "Native rotation base inventory passed (8)."
