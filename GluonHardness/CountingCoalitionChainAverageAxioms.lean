import GluonHardness.CountingCoalitionChainAverage
import Lean.Util.CollectAxioms
open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``CountingCoalitionChainAverage.literalKernel,
      ``CountingCoalitionChainAverage.literalKernel_eq_edgeKernel,
      ``CountingCoalitionChainAverage.both_project_literal_64,
      ``CountingCoalitionChainAverage.both_project_literal_values_64,
      ``CountingCoalitionChainAverage.both_project_literal_pos_64] do
    let axs ← collectAxioms name
    unless (axs.filter fun ax => !allowed.contains ax).isEmpty do
      throwError "Unexpected axioms for {name}: {axs}"
  logInfo "Literal coalition chain average strict inventory passed (5)."
