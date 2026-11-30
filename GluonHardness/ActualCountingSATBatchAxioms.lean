import GluonHardness.ActualCountingSATBatch
import Lean.Util.CollectAxioms
open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``SourceCountingReduction.ActualCountingSATBatch.compile,
      ``SourceCountingReduction.ActualCountingSATBatch.compile_polytime,
      ``SourceCountingReduction.ActualCountingSATBatch.recover_correct_local,
      ``SourceCountingReduction.ActualCountingSATBatch.queries_within] do
    let axs ← collectAxioms name
    unless (axs.filter fun ax => !allowed.contains ax).isEmpty do
      throwError "Unexpected axioms {name}: {axs}"
  logInfo "Actual SAT counting batch inventory passed (4)."
