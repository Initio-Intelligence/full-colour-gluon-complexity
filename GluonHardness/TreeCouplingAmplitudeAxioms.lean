import GluonHardness.TreeCouplingAmplitude
import Lean.Util.CollectAxioms
open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``Color.TreeCouplingAmplitude.degree,
      ``Color.TreeCouplingAmplitude.degree_leaf,
      ``Color.TreeCouplingAmplitude.degree_cubic,
      ``Color.TreeCouplingAmplitude.degree_quartic,
      ``Color.TreeCouplingAmplitude.join2_smul,
      ``Color.TreeCouplingAmplitude.join3_smul,
      ``Color.TreeCouplingAmplitude.current,
      ``Color.TreeCouplingAmplitude.amputated,
      ``Color.TreeCouplingAmplitude.current_scaling,
      ``Color.TreeCouplingAmplitude.amputated_scaling,
      ``Color.TreeCouplingAmplitude.totalCurrent,
      ``Color.TreeCouplingAmplitude.amplitude,
      ``Color.TreeCouplingAmplitude.degree_diagram,
      ``Color.TreeCouplingAmplitude.totalCurrent_scaling,
      ``Color.TreeCouplingAmplitude.amplitude_scaling,
      ``Color.TreeCouplingAmplitude.squaredNorm,
      ``Color.TreeCouplingAmplitude.squaredNorm_scaling,
      ``Color.TreeCouplingAmplitude.amplitude_one,
      ``Color.TreeCouplingAmplitude.squaredNorm_one,
      ``Color.TreeCouplingAmplitude.squaredNorm_factor_pos] do
    let axs ← collectAxioms name
    unless (axs.filter fun ax => !allowed.contains ax).isEmpty do
      throwError "Unexpected axioms for {name}: {axs}"
  logInfo "Literal coupling amplitude inventory passed (20)."
