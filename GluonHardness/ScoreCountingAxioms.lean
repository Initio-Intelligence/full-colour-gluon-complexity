import GluonHardness.WeightedScoreCounting
import GluonHardness.ClassedScoreCounting
import GluonHardness.ActualScoreCounting
import GluonHardness.ActualScoreCountingSemantics
import Lean.Util.CollectAxioms
open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``WeightedScoreCounting.polynomial,
      ``WeightedScoreCounting.count,
      ``WeightedScoreCounting.coeff_eq_count,
      ``WeightedScoreCounting.eval_eq_partition,
      ``WeightedScoreCounting.natDegree_le,
      ``WeightedScoreCounting.exact_interpolation,
      ``ClassedScoreCounting.score_bounds,
      ``ClassedScoreCounting.recoveredPolynomial,
      ``ClassedScoreCounting.recoveredPolynomial_eq,
      ``ClassedScoreCounting.recovered_coeff_count,
      ``SourceCountingReduction.ActualScoreCounting.Parameters,
      ``SourceCountingReduction.ActualScoreCounting.Input,
      ``SourceCountingReduction.ActualScoreCounting.parameterEncoding,
      ``SourceCountingReduction.ActualScoreCounting.inputEncoding,
      ``SourceCountingReduction.ActualScoreCounting.node,
      ``SourceCountingReduction.ActualScoreCounting.sample,
      ``SourceCountingReduction.ActualScoreCounting.samples,
      ``SourceCountingReduction.ActualScoreCounting.recover,
      ``SourceCountingReduction.ActualScoreCounting.recoverNat,
      ``SourceCountingReduction.ActualScoreCounting.node_polytime,
      ``SourceCountingReduction.ActualScoreCounting.sample_polytime,
      ``SourceCountingReduction.ActualScoreCounting.samples_polytime,
      ``SourceCountingReduction.ActualScoreCounting.recover_polytime,
      ``SourceCountingReduction.ActualScoreCounting.recoverNat_polytime,
      ``SourceCountingReduction.ActualScoreCountingSemantics.parameters,
      ``SourceCountingReduction.ActualScoreCountingSemantics.node_value,
      ``SourceCountingReduction.ActualScoreCountingSemantics.sample_valid,
      ``SourceCountingReduction.ActualScoreCountingSemantics.sample_value,
      ``SourceCountingReduction.ActualScoreCountingSemantics.samples_ofFn,
      ``SourceCountingReduction.ActualScoreCountingSemantics.recover_valid,
      ``SourceCountingReduction.ActualScoreCountingSemantics.quotient_eq_nat,
      ``SourceCountingReduction.ActualScoreCountingSemantics.recover_count,
      ``SourceCountingReduction.ActualScoreCountingSemantics.recoverNat_count] do
    let axs ← collectAxioms name
    unless (axs.filter fun ax => !allowed.contains ax).isEmpty do
      throwError "Unexpected axioms for {name}: {axs}"
  logInfo "Exact score counting inventory passed (33)."
