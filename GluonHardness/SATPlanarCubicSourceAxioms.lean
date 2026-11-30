import GluonHardness.SATPlanarCubicSource
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``SourceCountingReduction.SATPlanarCubicSource.literalRibbon,
      ``SourceCountingReduction.SATPlanarCubicSource.certificate,
      ``SourceCountingReduction.SATPlanarCubicSource.fromSAT,
      ``SourceCountingReduction.SATPlanarCubicSource.correct,
      ``SourceCountingReduction.SATPlanarCubicSource.clause_size,
      ``SourceCountingReduction.SATPlanarCubicSource.valid,
      ``SourceCountingReduction.SATPlanarCubicSource.cubic,
      ``SourceCountingReduction.SATPlanarCubicSource.baseRibbon,
      ``SourceCountingReduction.SATPlanarCubicSource.ribbon,
      ``SourceCountingReduction.SATPlanarCubicSource.incidence,
      ``SourceCountingReduction.SATPlanarCubicSource.genus_zero,
      ``SourceCountingReduction.SATPlanarCubicSource.incidence_left,
      ``SourceCountingReduction.SATPlanarCubicSource.incidence_right] do
    let axs ← collectAxioms name
    let unexpected := axs.filter fun ax => !allowed.contains ax
    unless unexpected.isEmpty do
      throwError "Unexpected axioms for {name}: {unexpected}"
  logInfo "SATPlanarCubicSource axiom allowlist passed (13 declarations)."
