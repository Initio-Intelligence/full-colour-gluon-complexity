import GluonHardness.ExactCountingPostprocess
import Lean.Util.CollectAxioms
open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``SourceCountingReduction.ExactCountingPostprocess.run,
      ``SourceCountingReduction.ExactCountingPostprocess.run_polytime,
      ``SourceCountingReduction.ExactCountingPostprocess.mem_FP,
      ``SourceCountingReduction.ExactCountingPostprocess.mem_FBPP,
      ``SourceCountingReduction.ExactCountingPostprocess.mem_FP_of_correct,
      ``SourceCountingReduction.ExactCountingPostprocess.mem_FBPP_of_correct] do
    let axs ← collectAxioms name
    unless (axs.filter fun ax => !allowed.contains ax).isEmpty do
      throwError "Unexpected axioms for {name}: {axs}"
  logInfo "ExactCountingPostprocessAxioms strict inventory passed (6)."
