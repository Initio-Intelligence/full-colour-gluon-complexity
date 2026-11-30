import GluonHardness.PhysicalAccuracyExtension

namespace SourceCountingReduction.ActualCoalitionLocalAccuracy
open RationalInterpolationRuntime CoalitionRibbonSplice CoalitionSubdivision EncodedCoalitionInputSemantics

/-- Only the finitely many actual queries must be accurate; no global correct
random-seed oracle is required. -/
theorem decision_independent_set {N M : Nat} (ι : Incidence N M)
    (hsource : SourceGenusZero ι) (hN : 0<N) (K : Nat)
    (f : SharedPhysicalQuery.Query → Fraction)
    (hf : ∀q∈ActualCoalitionQuerySupport.queries (input ι,K),
      PhysicalAccuracyExtension.Accurate q (f q)) :
    ActualCoalitionEvaluator.decide f (input ι,K)=true ↔
      ∃s : Fin N → Bool,(∀j,¬(s (left ι j)=true ∧ s (right ι j)=true)) ∧
        (K : Int)≤∑i : Fin N,if s i then (1 : Int) else 0 := by
  obtain ⟨h,hc,he⟩ := PhysicalAccuracyExtension.extend _ f hf
  rw [←ActualCoalitionQuerySupport.decide_congr (input ι,K) h f he]
  exact ActualCoalitionEvaluatorSemantics.decision_independent_set ι hsource hN K h hc

#print axioms decision_independent_set
end SourceCountingReduction.ActualCoalitionLocalAccuracy
