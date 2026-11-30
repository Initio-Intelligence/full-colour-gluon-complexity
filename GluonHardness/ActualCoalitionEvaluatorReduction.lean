import GluonHardness.ActualCoalitionEvaluatorRuntime
import GluonHardness.ActualCoalitionEvaluatorSemantics

/-! One executable polynomial-time Boolean function decides independent set
on every positive-size cubic incidence input with the stated Euler certificate,
assuming a deterministic polynomial-time correct physical evaluator. This
statement does not assert completeness of the encoded source promise problem. -/
namespace SourceCountingReduction.ActualCoalitionEvaluatorReduction
open Turing.MultiTapeTM RationalInterpolationRuntime
open CoalitionRibbonSplice CoalitionSubdivision EncodedCoalitionInputSemantics

theorem deterministic_reduction (f : SharedPhysicalQuery.Query → Fraction)
    (hf : ComputableInPolyTime f SharedPhysicalQueryRuntime.queryEncoding fractionEncoding)
    (hc : ActualPrimalEvaluatorSemantics.Correct f) :
    ComputableInPolyTime (ActualCoalitionEvaluator.decide f)
      ActualCoalitionEvaluatorRuntime.inputEncoding encBool ∧
    ∀ (N M : Nat) (ι : Incidence N M), SourceGenusZero ι → 0<N → ∀ K : Nat,
      ActualCoalitionEvaluator.decide f (input ι,K)=true ↔
        ∃ s : Fin N → Bool,(∀ j,¬(s (left ι j)=true ∧ s (right ι j)=true)) ∧
          (K : Int)≤∑ i : Fin N,if s i then (1 : Int) else 0 := by
  refine ⟨ActualCoalitionEvaluatorRuntime.decide_polytime f hf,?_⟩
  intro N M ι hsource hN K
  exact ActualCoalitionEvaluatorSemantics.decision_independent_set ι hsource hN K f hc

#print axioms deterministic_reduction
end SourceCountingReduction.ActualCoalitionEvaluatorReduction
