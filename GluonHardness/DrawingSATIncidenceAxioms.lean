import GluonHardness.DrawingSATIncidence
import GluonHardness.DrawingSourceRibbonAxioms
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``SourceCountingReduction.DrawingSATIncidence.source_incident,
      ``SourceCountingReduction.DrawingSATIncidence.incidence_no_isolated,
      ``SourceCountingReduction.DrawingSATIncidence.ribbon,
      ``SourceCountingReduction.DrawingSATIncidence.compiledBound,
      ``SourceCountingReduction.DrawingSATIncidence.compiled_fits,
      ``SourceCountingReduction.DrawingSATIncidence.compiledRibbon] do
    let axs ← collectAxioms name
    let unexpected := axs.filter fun ax => !allowed.contains ax
    unless unexpected.isEmpty do
      throwError "Unexpected axioms for {name}: {unexpected}"
  logInfo "Actual drawn SAT incidence ribbon axiom allowlist passed (6 declarations)."
