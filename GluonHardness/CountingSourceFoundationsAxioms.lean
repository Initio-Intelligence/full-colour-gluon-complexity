import GluonHardness.ExactOneToOrdinarySATCounting
import GluonHardness.ISRegularizerCountingLocal
import GluonHardness.CNFIndependentCounting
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
      ``SourceCountingReduction.CNFIndependentCounting.cardinality] do
    let axs ← collectAxioms name
    let unexpected := axs.filter fun ax=>!allowed.contains ax
    unless unexpected.isEmpty do
      throwError "Unexpected axioms {name}: {unexpected}"
  logInfo "Counting source foundations inventory passed (38)."
