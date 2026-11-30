import GluonHardness.ExactCountingDecision
import Lean.Util.CollectAxioms
open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``SourceCountingReduction.ExactCountingDecision.positive_mem_P,
      ``SourceCountingReduction.ExactCountingDecision.positive_mem_BPP,
      ``SourceCountingReduction.ExactCountingDecision.SAT_mem_P_of_SharpSAT,
      ``SourceCountingReduction.ExactCountingDecision.SAT_mem_BPP_of_SharpSAT,
      ``SourceCountingReduction.ExactCountingDecision.P_eq_NP_of_SharpSAT,
      ``SourceCountingReduction.ExactCountingDecision.NP_subset_BPP_of_SharpSAT] do
    let axs ← collectAxioms name
    unless (axs.filter fun ax => !allowed.contains ax).isEmpty do
      throwError "Unexpected axioms {name}: {axs}"
  logInfo "Exact counting decision consequences inventory passed (6)."
