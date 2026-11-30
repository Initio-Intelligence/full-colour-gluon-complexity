import GluonHardness.CountingCoalitionAverage
import GluonHardness.CountingWheelPartition
import GluonHardness.CountingColorMixerMatrix
import GluonHardness.CountingProjectedNetwork
import GluonHardness.CountingNetworkSamples
import Lean.Util.CollectAxioms
open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``CountingCoalitionAverage.chainApply,
      ``CountingCoalitionAverage.edgeKernel,
      ``CountingCoalitionAverage.chain_apply_sum,
      ``CountingCoalitionAverage.chain_byType,
      ``CountingCoalitionAverage.sum_same,
      ``CountingCoalitionAverage.sum_distinct,
      ``CountingCoalitionAverage.right_project_64,
      ``CountingCoalitionAverage.project_byType_64,
      ``CountingCoalitionAverage.logicalKernel,
      ``CountingCoalitionAverage.both_project_64,
      ``CountingCoalitionAverage.logicalKernel_pos,
      ``CountingWheelPartition.Config,
      ``CountingWheelPartition.states,
      ``CountingWheelPartition.Wheel,
      ``CountingWheelPartition.fiberEquiv,
      ``CountingWheelPartition.wheel_card,
      ``CountingWheelPartition.fiber_card,
      ``CountingWheelPartition.Independent,
      ``CountingWheelPartition.independentCount,
      ``CountingWheelPartition.edgeProduct,
      ``CountingWheelPartition.partition,
      ``CountingWheelPartition.factor,
      ``CountingWheelPartition.factor_pos,
      ``CountingWheelPartition.edgeProduct_eq,
      ``CountingWheelPartition.edgeProduct_zero,
      ``CountingWheelPartition.partition_by_states,
      ``CountingWheelPartition.partition_count,
      ``CountingWheelPartition.bonus_eq_selectedCount,
      ``CountingWheelPartition.port,
      ``CountingWheelPartition.port_state,
      ``CountingColorMixerMatrix.applyLinear,
      ``CountingColorMixerMatrix.projectLinear,
      ``CountingColorMixerMatrix.projectLinear_apply,
      ``CountingColorMixerMatrix.delta,
      ``CountingColorMixerMatrix.projectEntry,
      ``CountingColorMixerMatrix.residualEntry,
      ``CountingColorMixerMatrix.delta_decomposition,
      ``CountingColorMixerMatrix.project_matrix,
      ``CountingColorMixerMatrix.fullPower_entry,
      ``CountingColorMixerMatrix.both_project_matrix,
      ``CountingProjectedNetwork.Pair,
      ``CountingProjectedNetwork.Interior,
      ``CountingProjectedNetwork.Config,
      ``CountingProjectedNetwork.Boundary,
      ``CountingProjectedNetwork.inside,
      ``CountingProjectedNetwork.weight,
      ``CountingProjectedNetwork.projected,
      ``CountingProjectedNetwork.remainder,
      ``CountingProjectedNetwork.polynomial,
      ``CountingProjectedNetwork.interior_sum,
      ``CountingProjectedNetwork.top_coefficient,
      ``CountingProjectedNetwork.degree_bound,
      ``CountingProjectedNetwork.wheelBoundary,
      ``CountingProjectedNetwork.wheelBoundary_state,
      ``CountingProjectedNetwork.wheel_top_coefficient,
      ``CountingNetworkSamples.sample,
      ``CountingNetworkSamples.sample_eq,
      ``CountingNetworkSamples.sample_node,
      ``CountingNetworkSamples.recover_coefficient] do
    let axs ← collectAxioms name
    unless (axs.filter fun ax => !allowed.contains ax).isEmpty do
      throwError "Unexpected axioms {name}: {axs}"
  logInfo "Projected network inventory passed (59)."
