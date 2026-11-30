import GluonHardness.EncodedCountingGlobalRotationRuntime
import Lean.Util.CollectAxioms
open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``EncodedCountingGlobalRotation.swap_polytime,
      ``EncodedCountingGlobalRotation.stripSize_polytime,
      ``EncodedCountingGlobalRotation.leftSize_polytime,
      ``EncodedCountingGlobalRotation.longSize_polytime,
      ``EncodedCountingGlobalRotation.stripTable_polytime,
      ``EncodedCountingGlobalRotation.stripPrev_polytime,
      ``EncodedCountingGlobalRotation.leftNext_polytime,
      ``EncodedCountingGlobalRotation.longNext_polytime,
      ``EncodedCountingGlobalRotation.longTable_polytime,
      ``EncodedCountingGlobalRotation.longPrev_polytime,
      ``EncodedCountingGlobalRotation.globalize_polytime,
      ``EncodedCountingGlobalRotation.baseNext_polytime,
      ``EncodedCountingGlobalRotation.front_polytime,
      ``EncodedCountingGlobalRotation.back_polytime,
      ``EncodedCountingGlobalRotation.cutCode_polytime,
      ``EncodedCountingGlobalRotation.cutCodes_polytime,
      ``EncodedCountingGlobalRotation.coarseInverse_polytime,
      ``EncodedCountingGlobalRotation.spliceInverse_polytime,
      ``EncodedCountingGlobalRotation.compile_polytime] do
    let axs ← collectAxioms name
    unless (axs.filter fun ax => !allowed.contains ax).isEmpty do
      throwError "Unexpected axioms {name}: {axs}"
  logInfo "EncodedCountingGlobalRotationRuntime inventory passed (19)."
