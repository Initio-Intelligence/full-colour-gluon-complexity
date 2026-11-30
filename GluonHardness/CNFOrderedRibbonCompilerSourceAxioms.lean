import GluonHardness.CNFOrderedRibbonCompilerSource
import GluonHardness.CNFOrderedRibbonCompilerAxioms
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [
      ``SourceCountingReduction.ClauseRibbon.compiledClauseOrder,
      ``SourceCountingReduction.ClauseRibbon.compiledClauseOrder_step,
      ``SourceCountingReduction.ClauseRibbon.compiledOccurrence_clause,
      ``SourceCountingReduction.ClauseRibbon.compiledClauseOrder_sameCycle,
      ``SourceCountingReduction.ClauseRibbon.localClause_short,
      ``SourceCountingReduction.ClauseRibbon.globalClause_short,
      ``SourceCountingReduction.ClauseRibbon.compiledClauseOrder_short,
      ``SourceCountingReduction.ClauseRibbon.compiledDartEquiv,
      ``SourceCountingReduction.ClauseRibbon.compiledDart_rotation,
      ``SourceCountingReduction.ClauseRibbon.compiledDart_flip,
      ``SourceCountingReduction.ClauseRibbon.compiledDart_face,
      ``SourceCountingReduction.ClauseRibbon.compiled_incidence_euler,
      ``SourceCountingReduction.ClauseRibbon.compiledSourceOutput,
      ``SourceCountingReduction.ClauseRibbon.sourceCompilerOutput] do
    let axs ← collectAxioms name
    let unexpected := axs.filter fun ax => !allowed.contains ax
    unless unexpected.isEmpty do
      throwError "Unexpected axioms for {name}: {unexpected}"
  logInfo "Clause-to-actual-compiler composition inventory passed (14); compiler bridge inventory imported (43)."
