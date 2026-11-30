import GluonHardness.FixedCouplingEvaluatorTransfer
import GluonHardness.ComputableCouplingNormalization

/-! Promise-preserving deterministic and fair-bit randomized transfers from any
fixed nonzero polynomial-time computable real coupling to the unit-coupling
evaluator contract. The contracts `Correct` and `RandomizedCorrect` and the
normalizing machines are those of `FixedCouplingEvaluatorTransfer`. -/
namespace SourceCountingReduction.ComputableCouplingEvaluatorTransfer
open Turing.MultiTapeTM RationalInterpolationRuntime PhysicalEvaluatorPromise
open FixedCouplingPhysicalEvaluator FixedCouplingBisection FixedCouplingEvaluatorTransfer
open ComputableCouplingNormalization
set_option maxHeartbeats 1000000

noncomputable section
attribute [local instance] Classical.propDecidable

 theorem exists_deterministic_unit (g : ℝ) (hg : g≠0) (hcomp : PolyTimeComputableReal g)
    (P : Polynomial Nat) (f : SharedPhysicalQuery.Query→Fraction)
    (hc : FixedCouplingEvaluatorTransfer.Correct g P f)
    (ht : ComputableInPolyTime f SharedPhysicalQueryRuntime.queryEncoding fractionEncoding) :
    ∃f' : SharedPhysicalQuery.Query→Fraction,PhysicalEvaluatorPromise.Correct P f' ∧
      ComputableInPolyTime f' SharedPhysicalQueryRuntime.queryEncoding fractionEncoding := by
  obtain ⟨scale,hpoly,hden,herror⟩ :=
    ComputableCouplingNormalization.exists_inverse_coupling_powers g hg hcomp
  refine ⟨normalize scale f,?_,normalize_polytime scale hpoly f ht⟩
  intro q hq
  exact normalize_accurate g hg scale hden herror f q (hc (raise q) hq)

 theorem exists_randomized_unit (g : ℝ) (hg : g≠0) (hcomp : PolyTimeComputableReal g)
    (P p : Polynomial Nat) (F : SharedPhysicalQuery.Query×List Bool→Fraction)
    (hc : FixedCouplingEvaluatorTransfer.RandomizedCorrect g P p F)
    (ht : ComputableInPolyTime F SeededPhysicalMedian.evaluatorEncoding fractionEncoding) :
    ∃(F' : SharedPhysicalQuery.Query×List Bool→Fraction) (p' : Polynomial Nat),
      PhysicalEvaluatorPromise.RandomizedCorrect P p' F' ∧
      ComputableInPolyTime F' SeededPhysicalMedian.evaluatorEncoding fractionEncoding := by
  obtain ⟨scale,hpoly,hden,herror⟩ :=
    ComputableCouplingNormalization.exists_inverse_coupling_powers g hg hcomp
  exact ⟨randomizedNormalize scale F,raisedBudget p,
    randomizedNormalize_correct g hg scale hden herror P p F hc,
    randomizedNormalize_polytime scale hpoly F ht⟩

#print axioms exists_deterministic_unit
#print axioms exists_randomized_unit
end
end SourceCountingReduction.ComputableCouplingEvaluatorTransfer
