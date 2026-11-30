import GluonHardness.PhysicalQueryBitPromiseSAT
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [
      ``SourceCountingReduction.PhysicalQueryBitPromise.parameterBound,
      ``SourceCountingReduction.PhysicalQueryBitPromise.parameterBound_polytime,
      ``SourceCountingReduction.PhysicalQueryBitPromise.encoded_member_le,
      ``SourceCountingReduction.PhysicalQueryBitPromise.word_encoding_le,
      ``SourceCountingReduction.PhysicalQueryBitPromise.parameter_encoding_le,
      ``SourceCountingReduction.PhysicalQueryBitPromise.query_legs,
      ``SourceCountingReduction.PhysicalQueryBitPromise.actual_parameter_bounds,
      ``SourceCountingReduction.PhysicalQueryBitPromise.actual_query_legs,
      ``SourceCountingReduction.PhysicalQueryBitPromise.family_polynomial_bound,
      ``SourceCountingReduction.PhysicalQueryBitPromise.primal_polynomial_bound,
      ``SourceCountingReduction.PhysicalQueryBitPromise.sample_bound,
      ``SourceCountingReduction.PhysicalQueryBitPromise.coalition_polynomial_bound,
      ``SourceCountingReduction.PhysicalQueryBitPromise.planar_polynomial_bound,
      ``SourceCountingReduction.PhysicalQueryBitPromise.sat_base_eq,
      ``SourceCountingReduction.PhysicalQueryBitPromise.sat_compile_eq,
      ``SourceCountingReduction.PhysicalQueryBitPromise.sat_polynomial_bound] do
    let axs ← collectAxioms name
    let unexpected := axs.filter fun ax => !allowed.contains ax
    unless unexpected.isEmpty do
      throwError "Unexpected axioms for {name}: {unexpected}"
  logInfo "Actual physical query particle-count bit promise inventory passed (16)."
