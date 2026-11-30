import GluonHardness.ComputableCouplingCountingPhysicalHardness
import Lean.Util.CollectAxioms
open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``SourceCountingReduction.ComputableCouplingCountingPhysicalHardness.SharpSAT_polytime,
      ``SourceCountingReduction.ComputableCouplingCountingPhysicalHardness.SharpP_subset_FP,
      ``SourceCountingReduction.ComputableCouplingCountingPhysicalHardness.FP_eq_SharpP,
      ``SourceCountingReduction.ComputableCouplingCountingPhysicalHardness.SharpSAT_mem_FBPP,
      ``SourceCountingReduction.ComputableCouplingCountingPhysicalHardness.SharpP_subset_FBPP,
      ``SourceCountingReduction.ComputableCouplingCountingPhysicalHardness.P_eq_NP,
      ``SourceCountingReduction.ComputableCouplingCountingPhysicalHardness.NP_subset_BPP,
      ``SourceCountingReduction.ComputableCouplingCountingPhysicalHardness.no_deterministic_evaluator,
      ``SourceCountingReduction.ComputableCouplingCountingPhysicalHardness.no_randomized_evaluator,
      ``SourceCountingReduction.ComputableCouplingCountingPhysicalHardness.no_deterministic_counting_evaluator] do
    let axs ← collectAxioms name
    unless (axs.filter fun ax => !allowed.contains ax).isEmpty do
      throwError "Unexpected axioms {name}: {axs}"
  for name in [``SourceCountingReduction.ComputableCouplingNormalization.PolyTimeComputableReal,
      ``SourceCountingReduction.ComputableCouplingNormalization.PolyTimeComputableReal.of_isAlgebraic,
      ``SourceCountingReduction.ComputableCouplingNormalization.inverseSquare,
      ``SourceCountingReduction.ComputableCouplingNormalization.inverseSquare_polytime,
      ``SourceCountingReduction.ComputableCouplingNormalization.inverse_square_error,
      ``SourceCountingReduction.ComputableCouplingNormalization.exists_inverse_square_approximation,
      ``SourceCountingReduction.ComputableCouplingNormalization.relative_powers_of_approximation,
      ``SourceCountingReduction.ComputableCouplingNormalization.exists_inverse_coupling_powers,
      ``SourceCountingReduction.ComputableCouplingEvaluatorTransfer.exists_deterministic_unit,
      ``SourceCountingReduction.ComputableCouplingEvaluatorTransfer.exists_randomized_unit] do
    let axs ← collectAxioms name
    unless (axs.filter fun ax => !allowed.contains ax).isEmpty do
      throwError "Unexpected axioms {name}: {axs}"
  logInfo "ComputableCouplingCountingPhysicalHardness inventory passed (20)."
