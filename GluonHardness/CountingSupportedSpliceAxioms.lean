import GluonHardness.CountingSupportedSplice
import Lean.Util.CollectAxioms
open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``CountingSupportedSplice.orbitCount_mul_comm,
      ``CountingSupportedSplice.inverse_fixes,
      ``CountingSupportedSplice.inactive_count,
      ``CountingSupportedSplice.cycle_count] do
    let axs ← collectAxioms name
    unless (axs.filter fun ax => !allowed.contains ax).isEmpty do
      throwError "Unexpected axioms {name}: {axs}"
  logInfo "CountingSupportedSplice inventory passed (4)."
