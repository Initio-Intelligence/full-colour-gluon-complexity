import GluonHardness.PromisedSATPhysicalHardness
import GluonHardness.TreeComplexAmplitude
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``Color.TreeComplexAmplitude.complex_helicity_squaredNorm,
      ``SourceCountingReduction.PhysicalEvaluatorPromise.kinematicEncoding,
      ``SourceCountingReduction.PhysicalEvaluatorPromise.kinematicSize,
      ``SourceCountingReduction.PhysicalEvaluatorPromise.Within,
      ``SourceCountingReduction.PhysicalEvaluatorPromise.kinematicSize_le_query_size,
      ``SourceCountingReduction.PhysicalEvaluatorPromise.Correct,
      ``SourceCountingReduction.PhysicalEvaluatorPromise.RandomizedCorrect,
      ``SourceCountingReduction.PhysicalEvaluatorPromise.within_precision,
      ``SourceCountingReduction.PromisedSATPhysicalHardness.kinematicBound,
      ``SourceCountingReduction.PromisedSATPhysicalHardness.queries_within,
      ``SourceCountingReduction.PromisedSATPhysicalHardness.SAT_mem_P,
      ``SourceCountingReduction.PromisedSATPhysicalHardness.P_eq_NP,
      ``SourceCountingReduction.PromisedSATPhysicalHardness.SAT_mem_BPP,
      ``SourceCountingReduction.PromisedSATPhysicalHardness.NP_subset_BPP,
      ``SourceCountingReduction.PromisedSATPhysicalHardness.no_deterministic_evaluator,
      ``SourceCountingReduction.PromisedSATPhysicalHardness.no_randomized_evaluator] do
    let axs ← collectAxioms name
    let unexpected := axs.filter fun ax => !allowed.contains ax
    unless unexpected.isEmpty do
      throwError "Unexpected axioms for {name}: {unexpected}"
  logInfo "Promised physical hardness, input contract and helicity bridge inventory passed (16)."
