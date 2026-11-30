import GluonHardness.ActualSATCountingPostprocess
import GluonHardness.ActualCountingNormalizationAxioms
import Lean.Util.CollectAxioms
open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``CountingIncidenceSource.selectedCount_eq,
      ``CountingIncidenceSource.independent_iff,
      ``CountingIncidenceSource.setsEquiv,
      ``CountingIncidenceSource.count_eq,
      ``CountingIncidenceSource.fromSAT_count,
      ``SourceCountingReduction.ActualSATCountingPostprocess.Input,
      ``SourceCountingReduction.ActualSATCountingPostprocess.inputEncoding,
      ``SourceCountingReduction.ActualSATCountingPostprocess.parameters,
      ``SourceCountingReduction.ActualSATCountingPostprocess.recover,
      ``SourceCountingReduction.ActualSATCountingPostprocess.parameters_polytime,
      ``SourceCountingReduction.ActualSATCountingPostprocess.recover_polytime,
      ``SourceCountingReduction.ActualSATCountingPostprocess.recover_correct] do
    let axs ← collectAxioms name
    unless (axs.filter fun ax => !allowed.contains ax).isEmpty do
      throwError "Unexpected axioms {name}: {axs}"
  logInfo "SAT counting postprocessing inventory passed (12)."
