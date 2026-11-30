import GluonHardness.CountingCoarseBoundary
import GluonHardness.CountingCoarseBase
import GluonHardness.CountingCoarseTransfer
import GluonHardness.CountingCoarseVertices
import Lean.Util.CollectAxioms
open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``CountingCoarseBoundary.Cut,
      ``CountingCoarseBoundary.edgeBase,
      ``CountingCoarseBoundary.base,
      ``CountingCoarseBoundary.splice,
      ``CountingCoarseBoundary.boundary,
      ``CountingCoarseBoundary.boundary_wheel,
      ``CountingCoarseBoundary.boundary_front,
      ``CountingCoarseBoundary.boundary_back,
      ``CountingCoarseBoundary.reduced,
      ``CountingCoarseBoundary.coordinates,
      ``CountingCoarseBoundary.coordinates_boundary,
      ``CountingCoarseBoundary.orbitCount_sum,
      ``CountingCoarseBoundary.pair_cycles,
      ``CountingCoarseBoundary.boundary_cycles,
      ``CountingCoarseBoundary.wheel_cycles,
      ``CountingCoarseBoundary.edge_base_cycles,
      ``CountingCoarseBoundary.base_cycles,
      ``CountingCoarseBoundary.splice_count,
      ``CountingCoarseBoundary.expanded_faces,
      ``CountingCoarseBoundary.card_cut,
      ``CountingCoarseBoundary.splice_cycles] do
    let axs ← collectAxioms name
    unless (axs.filter fun ax => !allowed.contains ax).isEmpty do
      throwError "Unexpected axioms {name}: {axs}"
  logInfo "CountingCoarseAxioms inventory passed (21)."
