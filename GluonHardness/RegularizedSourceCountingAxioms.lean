import GluonHardness.ISRegularizerCountingGraph
import GluonHardness.CNFOrderedDeficitCounting
import GluonHardness.ExactOneRegularizerCounting
import GluonHardness.ActualSATCubicCounting
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [
      ``SourceCountingReduction.ISRegularizerCountingGraph.selectionsEquiv,
      ``SourceCountingReduction.ISRegularizerCountingGraph.selectionsEquiv_eq,
      ``SourceCountingReduction.ISRegularizerCountingGraph.saturatedEquiv,
      ``SourceCountingReduction.ISRegularizerCountingGraph.base_independent,
      ``SourceCountingReduction.ISRegularizerCountingGraph.base_size,
      ``SourceCountingReduction.ISRegularizerCountingGraph.baseEquiv,
      ``SourceCountingReduction.ISRegularizerCountingGraph.cardinality,
      ``SourceCountingReduction.ISRegularizerCountingGraph.constant_factor,
      ``SourceCountingReduction.CNFOrderedDeficitCounting.deficit_count,
      ``SourceCountingReduction.CNFOrderedDeficitCounting.deficit_split,
      ``SourceCountingReduction.CNFOrderedDeficitCounting.occurrence_weight,
      ``SourceCountingReduction.CNFOrderedDeficitCounting.selected_clause_weight,
      ``SourceCountingReduction.CNFOrderedDeficitCounting.false_occurrence_count,
      ``SourceCountingReduction.CNFOrderedDeficitCounting.witnessSelection,
      ``SourceCountingReduction.CNFOrderedDeficitCounting.witnessSelection_number,
      ``SourceCountingReduction.CNFOrderedDeficitCounting.deficit_identity,
      ``SourceCountingReduction.ExactOneRegularizerCounting.witness_satisfies,
      ``SourceCountingReduction.ExactOneRegularizerCounting.clause_deficit_sums,
      ``SourceCountingReduction.ExactOneRegularizerCounting.unselected_deficits_witness,
      ``SourceCountingReduction.ExactOneRegularizerCounting.unselected_deficits,
      ``SourceCountingReduction.ExactOneRegularizerCounting.size_bound,
      ``SourceCountingReduction.ExactOneRegularizerCounting.regularized_count,
      ``SourceCountingReduction.ExactOneRegularizerCounting.fromSAT_count,
      ``SourceCountingReduction.ActualSATCubicCounting.compile,
      ``SourceCountingReduction.ActualSATCubicCounting.compile_polytime,
      ``SourceCountingReduction.ActualSATCubicCounting.compile_eq,
      ``SourceCountingReduction.ActualSATCubicCounting.factor,
      ``SourceCountingReduction.ActualSATCubicCounting.factor_pos,
      ``SourceCountingReduction.ActualSATCubicCounting.count_eq,
      ``SourceCountingReduction.ActualSATCubicCounting.count_div_factor,
      ``SourceCountingReduction.ActualSATCubicCounting.sourceClauses_polytime,
      ``SourceCountingReduction.ActualSATCubicCounting.factor_polytime,
      ``SourceCountingReduction.ActualSATCubicCounting.postprocess,
      ``SourceCountingReduction.ActualSATCubicCounting.postprocess_polytime,
      ``SourceCountingReduction.ActualSATCubicCounting.postprocess_correct] do
    let axs ← collectAxioms name
    let unexpected := axs.filter fun ax=>!allowed.contains ax
    unless unexpected.isEmpty do
      throwError "Unexpected axioms {name}: {unexpected}"
  logInfo "Regularized source count inventory passed (35)."
