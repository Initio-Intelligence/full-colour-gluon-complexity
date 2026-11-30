import GluonHardness.ActualCoalitionParametersSemantics
import GluonHardness.ActualRibbonEvaluator

/-! Finite source-to-physical-evaluator composition. The certified query ribbon
still uses semantic finite enumerations here; no source-compiler runtime or full
hardness theorem is asserted by this module. -/
noncomputable section
namespace SourceCountingReduction.ActualCoalitionPhysical
open RationalInterpolationRuntime ActualCoalitionParameters ActualClassedRecovery
open CoalitionRibbonSplice CoalitionSubdivision
open Color.EncodedMedialTableSemantics
set_option maxHeartbeats 2000000
attribute [local irreducible] ActualPrimalEvaluator.recover

/-- Only the actual momentum/precision evaluator is used to obtain a count. -/
def countAnswer {v e : Nat} {g : SubdivisionInterpolation.EdgeList v e}
    (R : VariableSubdivision.GraphRibbon g) (f : SharedPhysicalQuery.Query → Fraction) : Fraction :=
  (ActualPrimalEvaluator.recover f ((e,rotationTable R.rotation),v),1)

theorem countAnswer_valid {v e : Nat} {g : SubdivisionInterpolation.EdgeList v e}
    (R : VariableSubdivision.GraphRibbon g) (f : SharedPhysicalQuery.Query → Fraction) :
    (countAnswer R f).2≠0 := by change (1 : Int)≠0; decide

theorem countAnswer_value {v e : Nat} (he : 0<e) {g : SubdivisionInterpolation.EdgeList v e}
    (R : VariableSubdivision.GraphRibbon g) (f : SharedPhysicalQuery.Query → Fraction)
    (hc : ActualPrimalEvaluatorSemantics.Correct f) :
    value (countAnswer R f)=(SubdivisionInterpolation.properColoringCount g : Rat) := by
  simp only [countAnswer,value,ActualRibbonEvaluator.coloring_count he R f hc,Int.cast_one,div_one,
    Int.cast_natCast]

def sourceEdges {N M : Nat} (ι : Incidence N M) : Nat :=
  (CoalitionOrientedGraphCompiler.compile (left ι) (right ι) (leftPort ι) (rightPort ι) (coefficient N)).length

def answers {N M : Nat} (ι : Incidence N M) (hsource : SourceGenusZero ι)
    (f : SharedPhysicalQuery.Query → Fraction) : Fin (sampleCount (sourceEdges ι)) → Fraction :=
  fun i => countAnswer (queryRibbon ι (coefficient N) hsource (sourceEdges ι+1) (i.val+1)) f

theorem subdivision_edges_positive {e : Nat} (he : 0<e) (extra : Fin e → Nat) :
    0<Fintype.card (VariableSubdivision.Edges extra) := by
  apply Fintype.card_pos_iff.mpr
  exact ⟨⟨⟨0,he⟩,⟨0,Nat.succ_pos _⟩⟩⟩

theorem answers_valid {N M : Nat} (ι : Incidence N M) (hsource : SourceGenusZero ι)
    (f : SharedPhysicalQuery.Query → Fraction) (i : Fin (sampleCount (sourceEdges ι))) :
    (answers ι hsource f i).2≠0 := countAnswer_valid _ _

theorem answers_value {N M : Nat} (ι : Incidence N M) (hsource : SourceGenusZero ι) (hN : 0<N)
    (f : SharedPhysicalQuery.Query → Fraction) (hc : ActualPrimalEvaluatorSemantics.Correct f)
    (i : Fin (sampleCount (sourceEdges ι))) :
    value (answers ι hsource f i)=(ClassedSubdivision.count
      (CoalitionWeightClasses.graph (left ι) (right ι) (leftPort ι) (rightPort ι) (coefficient N))
      (CoalitionWeightClasses.classes (left ι) (right ι) (leftPort ι) (rightPort ι) (coefficient N))
      (sourceEdges ι+1) (i.val+1) : Rat) := by
  have he : 0<sourceEdges ι := by
    unfold sourceEdges
    rw [CoalitionOrientedGraphCompiler.edge_count]
    omega
  unfold answers
  rw [countAnswer_value (R := queryRibbon ι (coefficient N) hsource (sourceEdges ι+1) (i.val+1))
    (by exact subdivision_edges_positive he _) f hc]
  rw [query_count ι (coefficient N) (sourceEdges ι+1) (i.val+1) (by omega) (by omega)]

def decide {N M : Nat} (ι : Incidence N M) (hsource : SourceGenusZero ι) (K : Nat)
    (f : SharedPhysicalQuery.Query → Fraction) : Bool :=
  ActualCoalitionParameters.decide (((N,M),K),
    (List.ofFn (fun i => (CoalitionWeightClasses.classes (left ι) (right ι) (leftPort ι) (rightPort ι)
      (coefficient N) i).val),List.ofFn (answers ι hsource f)))

/-- No exact-coloring-count premise remains: each answer is the actual finite
physical evaluator program on its certified subdivision graph. -/
theorem decision_independent_set {N M : Nat} (ι : Incidence N M)
    (hsource : SourceGenusZero ι) (hN : 0<N) (K : Nat)
    (f : SharedPhysicalQuery.Query → Fraction) (hc : ActualPrimalEvaluatorSemantics.Correct f) :
    decide ι hsource K f=true ↔
      ∃ s : Fin N → Bool,(∀ j,¬(s (left ι j)=true ∧ s (right ι j)=true)) ∧
        (K : Int)≤∑ i : Fin N,if s i then (1 : Int) else 0 := by
  exact ActualCoalitionParametersSemantics.decision_independent_set
    (left ι) (right ι) (leftPort ι) (rightPort ι) hN (answers ι hsource f)
    (answers_valid ι hsource f) (answers_value ι hsource hN f hc)

#print axioms countAnswer_value
#print axioms subdivision_edges_positive
#print axioms answers_value
#print axioms decision_independent_set
end SourceCountingReduction.ActualCoalitionPhysical
