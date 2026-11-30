import GluonHardness.EncodedCountingGlobalGraphRibbon
import Lean.Util.CollectAxioms
open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [
    ``EncodedCountingGlobalGraphRibbon.Input,
    ``EncodedCountingGlobalGraphRibbon.inputEncoding,
    ``EncodedCountingGlobalGraphRibbon.compile,
    ``EncodedCountingGlobalGraphRibbon.compile_polytime,
    ``EncodedCountingGlobalGraphRibbon.rotation_eq,
    ``EncodedCountingGlobalGraphRibbon.compile_eq] do
    let axs ← collectAxioms name
    unless (axs.filter fun ax => !allowed.contains ax).isEmpty do
      throwError "Unexpected axioms {name}: {axs}"
  logInfo "Native global ribbon adapter inventory passed (6)."
