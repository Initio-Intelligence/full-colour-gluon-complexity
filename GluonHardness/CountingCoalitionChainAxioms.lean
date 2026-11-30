import GluonHardness.CountingCoalitionChain
import Lean.Util.CollectAxioms
open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``CountingCoalitionChain.Pair,
      ``CountingCoalitionChain.FivePairs,
      ``CountingCoalitionChain.pack,
      ``CountingCoalitionChain.unpack,
      ``CountingCoalitionChain.fivePairEquiv,
      ``CountingCoalitionChain.assemble,
      ``CountingCoalitionChain.interior,
      ``CountingCoalitionChain.interior_assemble,
      ``CountingCoalitionChain.assemble_interior,
      ``CountingCoalitionChain.edge_max_iff,
      ``CountingCoalitionChain.assemble_max_iff,
      ``CountingCoalitionChain.FullFiber,
      ``CountingCoalitionChain.InternalFiber,
      ``CountingCoalitionChain.boundaryEquiv,
      ``CountingCoalitionChain.BetaFiber,
      ``CountingCoalitionChain.AlphaFiber,
      ``CountingCoalitionChain.ChainFiber,
      ``CountingCoalitionChain.chainEquiv,
      ``CountingCoalitionChain.edgeCount,
      ``CountingCoalitionChain.edgeCount_eq,
      ``CountingCoalitionChain.edgeCount_rat_eq] do
    let axs ← collectAxioms name
    unless (axs.filter fun ax => !allowed.contains ax).isEmpty do
      throwError "Unexpected axioms for {name}: {axs}"
  logInfo "Literal coalition chain fiber strict inventory passed (21)."
