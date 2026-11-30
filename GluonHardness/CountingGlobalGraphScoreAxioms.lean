import GluonHardness.CountingGlobalGraphSeparation
import GluonHardness.CountingLiteralNetworkAxioms
import Lean.Util.CollectAxioms
open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``CountingGlobalGraphScore.Colors,
      ``CountingGlobalGraphScore.wheels,
      ``CountingGlobalGraphScore.chains,
      ``CountingGlobalGraphScore.strips,
      ``CountingGlobalGraphScore.chainGraph,
      ``CountingGlobalGraphScore.chain_score,
      ``CountingGlobalGraphScore.pull,
      ``CountingGlobalGraphScore.graph_score_pieces,
      ``CountingGlobalGraphScore.graph_score,
      ``CountingGlobalGraphSeparation.bounded_target_iff,
      ``CountingGlobalGraphSeparation.baseline,
      ``CountingGlobalGraphSeparation.target_iff] do
    let axs ← collectAxioms name
    unless (axs.filter fun ax => !allowed.contains ax).isEmpty do
      throwError "Unexpected axioms {name}: {axs}"
  logInfo "Global score inventory passed (12)."
