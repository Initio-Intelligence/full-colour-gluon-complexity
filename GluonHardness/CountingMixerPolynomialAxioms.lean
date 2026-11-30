import GluonHardness.CubicIndependentMultiplicity
import GluonHardness.CountingMixerPolynomial
import Lean.Util.CollectAxioms
open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``CubicIndependentMultiplicity.selectedCount,
      ``CubicIndependentMultiplicity.touchedCount,
      ``CubicIndependentMultiplicity.touched_eq_three_selected,
      ``CubicIndependentMultiplicity.three_selected_le,
      ``CubicIndependentMultiplicity.product_two_values,
      ``CubicIndependentMultiplicity.fixed_size_factor,
      ``CountingMixerPolynomial.polynomial,
      ``CountingMixerPolynomial.linear_degree,
      ``CountingMixerPolynomial.degree_bound,
      ``CountingMixerPolynomial.top_coefficient,
      ``CountingMixerPolynomial.eval_eq,
      ``CountingMixerPolynomial.node,
      ``CountingMixerPolynomial.node_injective,
      ``CountingMixerPolynomial.node_eq_mixer_parameter,
      ``CountingMixerPolynomial.exact_interpolation] do
    let axs ← collectAxioms name
    unless (axs.filter fun ax => !allowed.contains ax).isEmpty do
      throwError "Unexpected axioms for {name}: {axs}"
  logInfo "Counting interpolation and cubic multiplicity inventory passed (15)."
