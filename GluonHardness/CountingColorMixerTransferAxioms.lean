import GluonHardness.CountingColorMixerLocalAxioms
import GluonHardness.CountingColorMixerTransfer
import Lean.Util.CollectAxioms
open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``CountingColorMixerTransfer.Pair,
      ``CountingColorMixerTransfer.Vector,
      ``CountingColorMixerTransfer.totalS,
      ``CountingColorMixerTransfer.column,
      ``CountingColorMixerTransfer.totalD,
      ``CountingColorMixerTransfer.apply,
      ``CountingColorMixerTransfer.kernel,
      ``CountingColorMixerTransfer.sum_ne,
      ``CountingColorMixerTransfer.apply_sum,
      ``CountingColorMixerTransfer.totalS_apply,
      ``CountingColorMixerTransfer.column_apply,
      ``CountingColorMixerTransfer.square_add,
      ``CountingColorMixerTransfer.apply_add,
      ``CountingColorMixerTransfer.apply_smul,
      ``CountingColorMixerTransfer.totalD_apply,
      ``CountingColorMixerTransfer.kernel_apply,
      ``CountingColorMixerTransfer.apply_kernel,
      ``CountingColorMixerTransfer.project,
      ``CountingColorMixerTransfer.residual,
      ``CountingColorMixerTransfer.project_apply,
      ``CountingColorMixerTransfer.kernel_eq_project,
      ``CountingColorMixerTransfer.residual_apply,
      ``CountingColorMixerTransfer.power,
      ``CountingColorMixerTransfer.power_succ_formula,
      ``CountingColorMixerTransfer.power_even,
      ``CountingColorMixerTransfer.project_same,
      ``CountingColorMixerTransfer.project_distinct,
      ``CountingColorMixerTransfer.fullApply,
      ``CountingColorMixerTransfer.fullApply_eq,
      ``CountingColorMixerTransfer.fullPower,
      ``CountingColorMixerTransfer.fullPower_eq,
      ``CountingColorMixerTransfer.fullPower_even] do
    let axs ← collectAxioms name
    unless (axs.filter fun ax=>!allowed.contains ax).isEmpty do
      throwError "Unexpected axioms {name}: {axs}"
  logInfo "Color mixer transfer inventory passed (32)."
