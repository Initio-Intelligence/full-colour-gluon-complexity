import GluonHardness.PromisedCountingPhysicalHardness
import Lean.Util.CollectAxioms
open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``SourceCountingReduction.PromisedCountingPhysicalHardness.kinematicBound,
      ``SourceCountingReduction.PromisedCountingPhysicalHardness.rotation_correct,
      ``SourceCountingReduction.PromisedCountingPhysicalHardness.SharpSAT_polytime,
      ``SourceCountingReduction.PromisedCountingPhysicalHardness.SharpP_subset_FP,
      ``SourceCountingReduction.PromisedCountingPhysicalHardness.FP_eq_SharpP,
      ``SourceCountingReduction.PromisedCountingPhysicalHardness.SharpSAT_mem_FBPP,
      ``SourceCountingReduction.PromisedCountingPhysicalHardness.SharpP_subset_FBPP,
      ``SourceCountingReduction.PromisedCountingPhysicalHardness.P_eq_NP,
      ``SourceCountingReduction.PromisedCountingPhysicalHardness.NP_subset_BPP,
      ``SourceCountingReduction.PromisedCountingPhysicalHardness.no_deterministic_evaluator,
      ``SourceCountingReduction.PromisedCountingPhysicalHardness.no_randomized_evaluator,
      ``SourceCountingReduction.PromisedCountingPhysicalHardness.no_deterministic_counting_evaluator] do
    let axs ← collectAxioms name
    unless (axs.filter fun ax => !allowed.contains ax).isEmpty do
      throwError "Unexpected axioms {name}: {axs}"
  logInfo "PromisedCountingPhysicalHardness inventory passed (12)."
