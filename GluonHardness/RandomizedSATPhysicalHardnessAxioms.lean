import GluonHardness.RandomizedSATPhysicalHardness
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [
      ``SourceCountingReduction.RandomizedSATPhysicalHardness.base,
      ``SourceCountingReduction.RandomizedSATPhysicalHardness.base_polytime,
      ``SourceCountingReduction.RandomizedSATPhysicalHardness.coins,
      ``SourceCountingReduction.RandomizedSATPhysicalHardness.coins_polytime,
      ``SourceCountingReduction.RandomizedSATPhysicalHardness.decide,
      ``SourceCountingReduction.RandomizedSATPhysicalHardness.decide_polytime,
      ``SourceCountingReduction.RandomizedSATPhysicalHardness.deterministic_eq,
      ``SourceCountingReduction.RandomizedSATPhysicalHardness.answer,
      ``SourceCountingReduction.RandomizedSATPhysicalHardness.answer_correct,
      ``SourceCountingReduction.RandomizedSATPhysicalHardness.local_spec,
      ``SourceCountingReduction.RandomizedSATPhysicalHardness.correct_count,
      ``SourceCountingReduction.RandomizedSATPhysicalHardness.padded,
      ``SourceCountingReduction.RandomizedSATPhysicalHardness.padded_polytime,
      ``SourceCountingReduction.RandomizedSATPhysicalHardness.padded_correct_count,
      ``SourceCountingReduction.RandomizedSATPhysicalHardness.SAT_mem_BPP,
      ``SourceCountingReduction.RandomizedSATPhysicalHardness.NP_subset_BPP] do
    let axs ← collectAxioms name
    let unexpected := axs.filter fun ax => !allowed.contains ax
    unless unexpected.isEmpty do
      throwError "Unexpected axioms for {name}: {unexpected}"
  logInfo "Randomized original SAT physical hardness inventory passed (16)."
