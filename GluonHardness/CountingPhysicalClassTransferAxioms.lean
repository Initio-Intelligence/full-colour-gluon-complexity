import GluonHardness.CountingPhysicalClassTransfer
import Lean.Util.CollectAxioms
open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``SourceCountingReduction.CountingPhysicalClassTransfer.SharpP_subset_FP,
      ``SourceCountingReduction.CountingPhysicalClassTransfer.SharpP_subset_FBPP,
      ``SourceCountingReduction.CountingPhysicalClassTransfer.fixed_coupling_SharpSAT_polytime,
      ``SourceCountingReduction.CountingPhysicalClassTransfer.fixed_coupling_SharpP_subset_FP,
      ``SourceCountingReduction.CountingPhysicalClassTransfer.fixed_coupling_SharpSAT_mem_FBPP,
      ``SourceCountingReduction.CountingPhysicalClassTransfer.fixed_coupling_SharpP_subset_FBPP,
      ``SourceCountingReduction.CountingPhysicalClassTransfer.no_fixed_deterministic_evaluator,
      ``SourceCountingReduction.CountingPhysicalClassTransfer.no_fixed_randomized_evaluator] do
    let axs ← collectAxioms name
    unless (axs.filter fun ax => !allowed.contains ax).isEmpty do
      throwError "Unexpected axioms {name}: {axs}"
  logInfo "CountingPhysicalClassTransfer inventory passed (8)."
