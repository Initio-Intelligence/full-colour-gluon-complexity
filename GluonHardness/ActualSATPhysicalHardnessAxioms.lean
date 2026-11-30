import GluonHardness.ActualSATPhysicalHardness
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [
      ``SourceCountingReduction.ActualSATPhysicalHardness.prepared,
      ``SourceCountingReduction.ActualSATPhysicalHardness.compile,
      ``SourceCountingReduction.ActualSATPhysicalHardness.decide,
      ``SourceCountingReduction.ActualSATPhysicalHardness.prepared_polytime,
      ``SourceCountingReduction.ActualSATPhysicalHardness.compile_polytime,
      ``SourceCountingReduction.ActualSATPhysicalHardness.decide_polytime,
      ``SourceCountingReduction.ActualSATPhysicalHardness.decide_correct,
      ``SourceCountingReduction.ActualSATPhysicalHardness.SAT_mem_P,
      ``SourceCountingReduction.ActualSATPhysicalHardness.P_eq_NP] do
    let axs ← collectAxioms name
    let unexpected := axs.filter fun ax => !allowed.contains ax
    unless unexpected.isEmpty do
      throwError "Unexpected axioms for {name}: {unexpected}"
  logInfo "Actual deterministic SAT physical hardness inventory passed (9)."
