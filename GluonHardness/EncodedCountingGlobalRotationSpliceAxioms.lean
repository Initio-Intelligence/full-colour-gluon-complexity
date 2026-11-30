import GluonHardness.EncodedCountingGlobalRotationSplice
import Lean.Util.CollectAxioms
open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``EncodedCountingGlobalRotationSplice.number,
      ``EncodedCountingGlobalRotationSplice.number_injective,
      ``EncodedCountingGlobalRotationSplice.cutNumber,
      ``EncodedCountingGlobalRotationSplice.cutNumber_injective,
      ``EncodedCountingGlobalRotationSplice.cutCodes_eq,
      ``EncodedCountingGlobalRotationSplice.spliceInverse_eq] do
    let axs ← collectAxioms name
    unless (axs.filter fun ax=>!allowed.contains ax).isEmpty do
      throwError "Unexpected axioms {name}: {axs}"
  logInfo "Numeric supported splice inventory passed (6)."
