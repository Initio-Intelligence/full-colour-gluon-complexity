import GluonHardness.CountingCoarseEnumeration
import GluonHardness.EncodedCountingGlobalRotationCoarse
import Lean.Util.CollectAxioms
open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``CountingCoarseEnumeration.enumeration,
      ``CountingCoarseEnumeration.wheel,
      ``CountingCoarseEnumeration.front,
      ``CountingCoarseEnumeration.back,
      ``CountingCoarseEnumeration.inverse_wheel,
      ``CountingCoarseEnumeration.inverse_front,
      ``CountingCoarseEnumeration.inverse_back,
      ``EncodedCountingGlobalRotationCoarse.next_val,
      ``EncodedCountingGlobalRotationCoarse.prev_val,
      ``EncodedCountingGlobalRotationCoarse.wheel,
      ``EncodedCountingGlobalRotationCoarse.front,
      ``EncodedCountingGlobalRotationCoarse.back,
      ``EncodedCountingGlobalRotationCoarse.coarseInverse_eq] do
    let axs ← collectAxioms name
    unless (axs.filter fun ax=>!allowed.contains ax).isEmpty do
      throwError "Unexpected axioms {name}: {axs}"
  logInfo "Coarse numeric splice inventory passed (13)."
