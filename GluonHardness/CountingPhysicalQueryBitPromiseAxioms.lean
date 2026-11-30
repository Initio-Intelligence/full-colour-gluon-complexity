import GluonHardness.CountingPhysicalQueryBitPromise
import Lean.Util.CollectAxioms
open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``SourceCountingReduction.CountingPhysicalQueryBitPromise.bound,
      ``SourceCountingReduction.CountingPhysicalQueryBitPromise.score_bound,
      ``SourceCountingReduction.CountingPhysicalQueryBitPromise.sample_bound,
      ``SourceCountingReduction.CountingPhysicalQueryBitPromise.batch_bound,
      ``SourceCountingReduction.CountingPhysicalQueryBitPromise.batch_within] do
    let axs ← collectAxioms name
    unless (axs.filter fun ax => !allowed.contains ax).isEmpty do
      throwError "Unexpected axioms {name}: {axs}"
  logInfo "Counting physical query bit promise inventory passed (5)."
