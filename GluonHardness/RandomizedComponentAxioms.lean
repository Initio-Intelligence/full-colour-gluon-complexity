import GluonHardness.ActualCoalitionLocalAccuracy
import GluonHardness.ActualFractionMedianBatch
import GluonHardness.ActualFractionSanitize
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``SourceCountingReduction.ActualCoalitionQuerySupport.primal_congr,
      ``SourceCountingReduction.ActualCoalitionQuerySupport.decide_congr,
      ``SourceCountingReduction.ActualCoalitionQuerySupport.queries_polytime,
      ``SourceCountingReduction.ActualFractionMedian.balanced_polytime,
      ``SourceCountingReduction.ActualFractionMedian.median_polytime,
      ``SourceCountingReduction.ActualFractionMedianSemantics.filter_length,
      ``SourceCountingReduction.ActualFractionMedianSemantics.le_real,
      ``SourceCountingReduction.ActualFractionMedianSemantics.balanced_iff,
      ``SourceCountingReduction.ActualFractionMedianSemantics.median_mem_balanced,
      ``SourceCountingReduction.ActualFractionMedianSemantics.median_valid,
      ``SourceCountingReduction.ActualFractionMedianSemantics.rank_accuracy,
      ``SourceCountingReduction.ActualFractionMedianSemantics.median_accuracy,
      ``SourceCountingReduction.ActualFractionMedianAmplification.error_bound,
      ``SourceCountingReduction.ActualFractionMedianBatch.error_bound,
      ``SourceCountingReduction.ActualFractionMedianBatch.amplification_budget,
      ``SourceCountingReduction.ActualFractionMedianBatch.batch_one_third,
      ``SourceCountingReduction.ActualFractionSanitize.valid,
      ``SourceCountingReduction.ActualFractionSanitize.unchanged,
      ``SourceCountingReduction.ActualFractionSanitize.preserves_accuracy,
      ``SourceCountingReduction.ActualFractionSanitize.sanitize_polytime,
      ``SourceCountingReduction.PhysicalAccuracyExtension.rational_accuracy,
      ``SourceCountingReduction.PhysicalAccuracyExtension.exists_accurate,
      ``SourceCountingReduction.PhysicalAccuracyExtension.reference_correct,
      ``SourceCountingReduction.PhysicalAccuracyExtension.extend,
      ``SourceCountingReduction.ActualCoalitionLocalAccuracy.decision_independent_set] do
    let axs ← collectAxioms name
    let unexpected := axs.filter fun ax => !allowed.contains ax
    unless unexpected.isEmpty do
      throwError "Unexpected axioms for {name}: {unexpected}"
  logInfo "Randomized component checks passed; this is not a full randomized reduction."
