import GluonHardness.FixedCouplingSATPhysicalHardness
import Lean.Util.CollectAxioms
open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``SourceCountingReduction.FixedCouplingPhysicalEvaluator.Accurate,
      ``SourceCountingReduction.FixedCouplingPhysicalEvaluator.raise,
      ``SourceCountingReduction.FixedCouplingPhysicalEvaluator.normalizeReply,
      ``SourceCountingReduction.FixedCouplingPhysicalEvaluator.normalize,
      ``SourceCountingReduction.FixedCouplingPhysicalEvaluator.raise_polytime,
      ``SourceCountingReduction.FixedCouplingPhysicalEvaluator.normalize_polytime,
      ``SourceCountingReduction.FixedCouplingPhysicalEvaluator.product_error,
      ``SourceCountingReduction.FixedCouplingPhysicalEvaluator.scaled_product_error,
      ``SourceCountingReduction.FixedCouplingPhysicalEvaluator.normalizeReply_accurate,
      ``SourceCountingReduction.FixedCouplingPhysicalEvaluator.normalize_accurate,
      ``SourceCountingReduction.FixedCouplingEvaluatorTransfer.Correct,
      ``SourceCountingReduction.FixedCouplingEvaluatorTransfer.RandomizedCorrect,
      ``SourceCountingReduction.FixedCouplingEvaluatorTransfer.randomizedNormalize,
      ``SourceCountingReduction.FixedCouplingEvaluatorTransfer.raisedBudget,
      ``SourceCountingReduction.FixedCouplingEvaluatorTransfer.raised_size,
      ``SourceCountingReduction.FixedCouplingEvaluatorTransfer.raised_coins,
      ``SourceCountingReduction.FixedCouplingEvaluatorTransfer.randomizedNormalize_polytime,
      ``SourceCountingReduction.FixedCouplingEvaluatorTransfer.exists_deterministic_unit,
      ``SourceCountingReduction.FixedCouplingEvaluatorTransfer.randomizedNormalize_correct,
      ``SourceCountingReduction.FixedCouplingEvaluatorTransfer.exists_randomized_unit,
      ``SourceCountingReduction.FixedCouplingSATPhysicalHardness.SAT_mem_P,
      ``SourceCountingReduction.FixedCouplingSATPhysicalHardness.P_eq_NP,
      ``SourceCountingReduction.FixedCouplingSATPhysicalHardness.SAT_mem_BPP,
      ``SourceCountingReduction.FixedCouplingSATPhysicalHardness.NP_subset_BPP,
      ``SourceCountingReduction.FixedCouplingSATPhysicalHardness.no_deterministic_evaluator,
      ``SourceCountingReduction.FixedCouplingSATPhysicalHardness.no_randomized_evaluator] do
    let axs ← collectAxioms name
    unless (axs.filter fun ax => !allowed.contains ax).isEmpty do
      throwError "Unexpected axioms for {name}: {axs}"
  logInfo "Fixed coupling evaluator transfer strict inventory passed (26)."
