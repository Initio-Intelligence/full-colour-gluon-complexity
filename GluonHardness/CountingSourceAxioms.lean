import GluonHardness.ExactOneToOrdinarySATCounting
import GluonHardness.ISRegularizerCountingLocal
import GluonHardness.CNFIndependentCounting
import GluonHardness.CNFOrderedCounting
import GluonHardness.CNFOrderedCountingGraph
import GluonHardness.ISRegularizerCounting
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [
      ``SourceCountingReduction.ExactOneToOrdinarySATCounting.mem_clause_vars,
      ``SourceCountingReduction.ExactOneToOrdinarySATCounting.mem_compile_vars,
      ``SourceCountingReduction.ExactOneToOrdinarySATCounting.modelCount_compile,
      ``SourceCountingReduction.ExactOneToOrdinarySATCounting.modelCount_fromSAT,
      ``SourceCountingReduction.ExactOneToOrdinarySATCounting.witnessWeight,
      ``SourceCountingReduction.ExactOneToOrdinarySATCounting.trueCount,
      ``SourceCountingReduction.ExactOneToOrdinarySATCounting.falseCount,
      ``SourceCountingReduction.ExactOneToOrdinarySATCounting.flip_eval,
      ``SourceCountingReduction.ExactOneToOrdinarySATCounting.witnessWeight_clause,
      ``SourceCountingReduction.ExactOneToOrdinarySATCounting.trueCount_clause,
      ``SourceCountingReduction.ExactOneToOrdinarySATCounting.falseCount_clause,
      ``SourceCountingReduction.ExactOneToOrdinarySATCounting.witnessWeight_compile,
      ``SourceCountingReduction.ExactOneToOrdinarySATCounting.literalCounts_compile,
      ``SourceCountingReduction.ISRegularizerCountingLocal.maximumExtensions,
      ``SourceCountingReduction.ISRegularizerCountingLocal.maximumExtensions_eq,
      ``SourceCountingReduction.CNFIndependentCounting.Assignment,
      ``SourceCountingReduction.CNFIndependentCounting.Choices,
      ``SourceCountingReduction.CNFIndependentCounting.Witness,
      ``SourceCountingReduction.CNFIndependentCounting.Saturated,
      ``SourceCountingReduction.CNFIndependentCounting.assignmentFintype,
      ``SourceCountingReduction.CNFIndependentCounting.choicesFintype,
      ``SourceCountingReduction.CNFIndependentCounting.saturatedFintype,
      ``SourceCountingReduction.CNFIndependentCounting.selection,
      ``SourceCountingReduction.CNFIndependentCounting.selection_independent,
      ``SourceCountingReduction.CNFIndependentCounting.selectedVarsEquiv,
      ``SourceCountingReduction.CNFIndependentCounting.selectedClausesEquiv,
      ``SourceCountingReduction.CNFIndependentCounting.selection_size,
      ``SourceCountingReduction.CNFIndependentCounting.toSaturated,
      ``SourceCountingReduction.CNFIndependentCounting.saturated_variable,
      ``SourceCountingReduction.CNFIndependentCounting.assignment,
      ``SourceCountingReduction.CNFIndependentCounting.chosen,
      ``SourceCountingReduction.CNFIndependentCounting.chosen_spec,
      ``SourceCountingReduction.CNFIndependentCounting.selected_literal,
      ``SourceCountingReduction.CNFIndependentCounting.toWitness,
      ``SourceCountingReduction.CNFIndependentCounting.selection_toWitness,
      ``SourceCountingReduction.CNFIndependentCounting.selection_injective,
      ``SourceCountingReduction.CNFIndependentCounting.saturatedEquiv,
      ``SourceCountingReduction.CNFIndependentCounting.cardinality,
      ``SourceCountingReduction.CNFOrderedCounting.card_get_pred,
      ``SourceCountingReduction.CNFOrderedCounting.occurrence_count,
      ``SourceCountingReduction.CNFOrderedCounting.mem_vars_occurrence,
      ``SourceCountingReduction.CNFOrderedCounting.ofAssignment,
      ``SourceCountingReduction.CNFOrderedCounting.extend,
      ``SourceCountingReduction.CNFOrderedCounting.extend_lookup,
      ``SourceCountingReduction.CNFOrderedCounting.ofAssignment_extend,
      ``SourceCountingReduction.CNFOrderedCounting.ofAssignment_eq,
      ``SourceCountingReduction.CNFOrderedCounting.true_fibre_card,
      ``SourceCountingReduction.CNFOrderedCounting.cardinality_weight,
      ``SourceCountingReduction.CNFOrderedCounting.compiled_cardinality,
      ``SourceCountingReduction.CNFOrderedCountingGraph.extend,
      ``SourceCountingReduction.CNFOrderedCountingGraph.extend_val,
      ``SourceCountingReduction.CNFOrderedCountingGraph.Sets,
      ``SourceCountingReduction.CNFOrderedCountingGraph.setsFintype,
      ``SourceCountingReduction.CNFOrderedCountingGraph.count,
      ``SourceCountingReduction.CNFOrderedCountingGraph.selectionsEquiv,
      ``SourceCountingReduction.CNFOrderedCountingGraph.selectionsEquiv_eq,
      ``SourceCountingReduction.CNFOrderedCountingGraph.saturatedEquiv,
      ``SourceCountingReduction.CNFOrderedCountingGraph.count_eq,
      ``SourceCountingReduction.CNFOrderedCountingGraph.compiled_count,
      ``SourceCountingReduction.CNFOrderedCountingGraph.fromSAT_count,
      ``SourceCountingReduction.ISRegularizerCounting.Base,
      ``SourceCountingReduction.ISRegularizerCounting.Local,
      ``SourceCountingReduction.ISRegularizerCounting.Witness,
      ``SourceCountingReduction.ISRegularizerCounting.Saturated,
      ``SourceCountingReduction.ISRegularizerCounting.baseFintype,
      ``SourceCountingReduction.ISRegularizerCounting.localFintype,
      ``SourceCountingReduction.ISRegularizerCounting.saturatedFintype,
      ``SourceCountingReduction.ISRegularizerCounting.assemble,
      ``SourceCountingReduction.ISRegularizerCounting.assemble_independent,
      ``SourceCountingReduction.ISRegularizerCounting.assemble_size,
      ``SourceCountingReduction.ISRegularizerCounting.saturated_parts,
      ``SourceCountingReduction.ISRegularizerCounting.split,
      ``SourceCountingReduction.ISRegularizerCounting.saturatedEquiv,
      ``SourceCountingReduction.ISRegularizerCounting.cardinality] do
    let axs ← collectAxioms name
    let unexpected := axs.filter fun ax=>!allowed.contains ax
    unless unexpected.isEmpty do
      throwError "Unexpected axioms {name}: {unexpected}"
  logInfo "Counting source inventory passed (74)."
