import GluonHardness.ExactCountingClasses
import Lean.Util.CollectAxioms
open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``SourceCountingReduction.ExactCountingClasses.FP,
      ``SourceCountingReduction.ExactCountingClasses.FBPP,
      ``SourceCountingReduction.ExactCountingClasses.FP_subset_SharpP,
      ``SourceCountingReduction.ExactCountingClasses.FP_subset_FBPP,
      ``SourceCountingReduction.ExactCountingClasses.parsimonious_mem_FP,
      ``SourceCountingReduction.ExactCountingClasses.padded_success,
      ``SourceCountingReduction.ExactCountingClasses.mem_FBPP_of_variable_budget,
      ``SourceCountingReduction.ExactCountingClasses.parsimonious_mem_FBPP,
      ``SourceCountingReduction.ExactCountingClasses.SharpP_subset_FP_of_SharpSAT,
      ``SourceCountingReduction.ExactCountingClasses.SharpP_native_program_of_SharpSAT,
      ``SourceCountingReduction.ExactCountingClasses.FP_eq_SharpP_of_SharpSAT,
      ``SourceCountingReduction.ExactCountingClasses.SharpP_subset_FBPP_of_SharpSAT,
      ``SourceCountingReduction.ExactCountingClasses.SharpP_native_randomized_program_of_SharpSAT] do
    let axs ← collectAxioms name
    unless (axs.filter fun ax => !allowed.contains ax).isEmpty do
      throwError "Unexpected axioms for {name}: {axs}"
  logInfo "Exact counting classes strict inventory passed (13)."
