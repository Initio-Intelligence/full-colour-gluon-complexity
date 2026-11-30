import GluonHardness.SATPhysicalQueryAccuracy
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``SourceCountingReduction.SATPhysicalQueryAccuracy.Good,
      ``SourceCountingReduction.SATPhysicalQueryAccuracy.deterministic_eq_answer,
      ``SourceCountingReduction.SATPhysicalQueryAccuracy.SAT_mem_P,
      ``SourceCountingReduction.SATPhysicalQueryAccuracy.P_eq_NP,
      ``SourceCountingReduction.SATPhysicalQueryAccuracy.correct_count,
      ``SourceCountingReduction.SATPhysicalQueryAccuracy.padded_correct_count,
      ``SourceCountingReduction.SATPhysicalQueryAccuracy.SAT_mem_BPP,
      ``SourceCountingReduction.SATPhysicalQueryAccuracy.NP_subset_BPP] do
    let axs ← collectAxioms name
    let unexpected := axs.filter fun ax => !allowed.contains ax
    unless unexpected.isEmpty do
      throwError "Unexpected axioms for {name}: {unexpected}"
  logInfo "SAT support accuracy inventory passed (8)."
