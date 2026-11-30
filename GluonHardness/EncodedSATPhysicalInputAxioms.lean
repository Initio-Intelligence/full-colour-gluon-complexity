import GluonHardness.EncodedSATPhysicalInputSemantics
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [
      ``SourceCountingReduction.EncodedSATPhysicalInput.Input,
      ``SourceCountingReduction.EncodedSATPhysicalInput.inputEncoding,
      ``SourceCountingReduction.EncodedSATPhysicalInput.next,
      ``SourceCountingReduction.EncodedSATPhysicalInput.clauses,
      ``SourceCountingReduction.EncodedSATPhysicalInput.ordinary,
      ``SourceCountingReduction.EncodedSATPhysicalInput.baseRotation,
      ``SourceCountingReduction.EncodedSATPhysicalInput.prepared,
      ``SourceCountingReduction.EncodedSATPhysicalInput.compile,
      ``SourceCountingReduction.EncodedSATPhysicalInput.decide,
      ``SourceCountingReduction.EncodedSATPhysicalInput.next_polytime,
      ``SourceCountingReduction.EncodedSATPhysicalInput.clauses_polytime,
      ``SourceCountingReduction.EncodedSATPhysicalInput.ordinary_polytime,
      ``SourceCountingReduction.EncodedSATPhysicalInput.baseRotation_polytime,
      ``SourceCountingReduction.EncodedSATPhysicalInput.prepared_polytime,
      ``SourceCountingReduction.EncodedSATPhysicalInput.compile_polytime,
      ``SourceCountingReduction.EncodedSATPhysicalInput.decide_polytime,
      ``SourceCountingReduction.EncodedSATPhysicalInput.variable_table_eq,
      ``SourceCountingReduction.EncodedSATPhysicalInput.clause_table_lookup,
      ``SourceCountingReduction.EncodedSATPhysicalInput.Output,
      ``SourceCountingReduction.EncodedSATPhysicalInput.OutputLookup,
      ``SourceCountingReduction.EncodedSATPhysicalInput.outputLookup_cast,
      ``SourceCountingReduction.EncodedSATPhysicalInput.compiledSourceOutput_lookup,
      ``SourceCountingReduction.EncodedSATPhysicalInput.sourceCompilerOutput_lookup,
      ``SourceCountingReduction.EncodedSATPhysicalInput.literalRibbon_rotation,
      ``SourceCountingReduction.EncodedSATPhysicalInput.actual_next_eq,
      ``SourceCountingReduction.EncodedSATPhysicalInput.actual_output_lookup,
      ``SourceCountingReduction.EncodedSATPhysicalInput.actual_base_lookup,
      ``SourceCountingReduction.EncodedSATPhysicalInput.decide_correct] do
    let axs ← collectAxioms name
    let unexpected := axs.filter fun ax => !allowed.contains ax
    unless unexpected.isEmpty do
      throwError "Unexpected axioms for {name}: {unexpected}"
  logInfo "Original SAT supplied-order physical driver inventory passed (28)."
