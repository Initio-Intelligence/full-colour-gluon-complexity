import GluonHardness.CountingSATComposition
import Lean.Util.CollectAxioms
open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``SourceCountingReduction.CountingSATComposition.recover,
      ``SourceCountingReduction.CountingSATComposition.randomized,
      ``SourceCountingReduction.CountingSATComposition.coins,
      ``SourceCountingReduction.CountingSATComposition.vertexCount_polytime,
      ``SourceCountingReduction.CountingSATComposition.recover_polytime,
      ``SourceCountingReduction.CountingSATComposition.randomized_polytime,
      ``SourceCountingReduction.CountingSATComposition.coins_polytime,
      ``SourceCountingReduction.CountingSATComposition.recover_correct_local,
      ``SourceCountingReduction.CountingSATComposition.SharpSAT_polytime,
      ``SourceCountingReduction.CountingSATComposition.randomized_correct_local,
      ``SourceCountingReduction.CountingSATComposition.SharpSAT_mem_FBPP] do
    let axs ← collectAxioms name
    unless (axs.filter fun ax => !allowed.contains ax).isEmpty do
      throwError "Unexpected axioms {name}: {axs}"
  logInfo "CountingSATComposition inventory passed (11)."
