import GluonHardness.FixedCouplingCountingPhysicalHardness
import Lean.Util.CollectAxioms
open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``SourceCountingReduction.FixedCouplingCountingPhysicalHardness.SharpSAT_polytime,
      ``SourceCountingReduction.FixedCouplingCountingPhysicalHardness.SharpP_subset_FP,
      ``SourceCountingReduction.FixedCouplingCountingPhysicalHardness.FP_eq_SharpP,
      ``SourceCountingReduction.FixedCouplingCountingPhysicalHardness.SharpSAT_mem_FBPP,
      ``SourceCountingReduction.FixedCouplingCountingPhysicalHardness.SharpP_subset_FBPP,
      ``SourceCountingReduction.FixedCouplingCountingPhysicalHardness.P_eq_NP,
      ``SourceCountingReduction.FixedCouplingCountingPhysicalHardness.NP_subset_BPP,
      ``SourceCountingReduction.FixedCouplingCountingPhysicalHardness.no_deterministic_evaluator,
      ``SourceCountingReduction.FixedCouplingCountingPhysicalHardness.no_randomized_evaluator,
      ``SourceCountingReduction.FixedCouplingCountingPhysicalHardness.no_deterministic_counting_evaluator] do
    let axs ← collectAxioms name
    unless (axs.filter fun ax => !allowed.contains ax).isEmpty do
      throwError "Unexpected axioms {name}: {axs}"
  logInfo "FixedCouplingCountingPhysicalHardness inventory passed (10)."
