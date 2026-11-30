import GluonHardness.CountingSATRotationBridge
import Lean.Util.CollectAxioms
open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``SourceCountingReduction.CountingSATRotationBridge.ribbon,
      ``SourceCountingReduction.CountingSATRotationBridge.Correct,
      ``SourceCountingReduction.CountingSATRotationBridge.length,
      ``SourceCountingReduction.CountingSATRotationBridge.lookup,
      ``SourceCountingReduction.CountingSATRotationBridge.source_positive,
      ``SourceCountingReduction.CountingSATRotationBridge.recover_correct_local,
      ``SourceCountingReduction.CountingSATRotationBridge.queries_within,
      ``SourceCountingReduction.CountingSATRotationBridge.SharpSAT_polytime,
      ``SourceCountingReduction.CountingSATRotationBridge.SharpSAT_mem_FBPP] do
    let axs ← collectAxioms name
    unless (axs.filter fun ax => !allowed.contains ax).isEmpty do
      throwError "Unexpected axioms {name}: {axs}"
  logInfo "CountingSATRotationBridge inventory passed (9)."
