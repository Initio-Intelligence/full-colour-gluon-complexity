import GluonHardness.ActualCoalitionParameters
import GluonHardness.ActualWeightedThresholdSemantics
import GluonHardness.CoalitionWeightClasses

namespace SourceCountingReduction.ActualCoalitionParametersSemantics
open ActualCoalitionParameters RationalInterpolationRuntime ActualClassedRecovery
set_option maxHeartbeats 2000000

theorem weights_eq (N : Nat) : tupleEquiv Int (weights N)=CoalitionWeightClasses.weights (coefficient N) := by
  funext i
  fin_cases i <;> simp [tupleEquiv,weights,coefficient,CoalitionWeightClasses.weights,Int.negSucc_eq] <;> ring

theorem decision_independent_set {N M K : Nat} (left right : Fin M → Fin N)
    (lp rp : Fin M → Fin 3) (hN : 0<N)
    (ys : Fin (sampleCount (CoalitionOrientedGraphCompiler.compile left right lp rp (coefficient N)).length) → Fraction)
    (hy : ∀ i,(ys i).2≠0)
    (hcounts : ∀ i,value (ys i)=(ClassedSubdivision.count
      (CoalitionWeightClasses.graph left right lp rp (coefficient N))
      (CoalitionWeightClasses.classes left right lp rp (coefficient N))
      ((CoalitionOrientedGraphCompiler.compile left right lp rp (coefficient N)).length+1) (i.val+1) : Rat)) :
    decide (((N,M),K),(List.ofFn (fun i =>
      (CoalitionWeightClasses.classes left right lp rp (coefficient N) i).val),List.ofFn ys))=true ↔
      ∃ s : Fin N → Bool,(∀ j,¬(s (left j)=true ∧ s (right j)=true)) ∧
        (K : Int)≤∑ i : Fin N,if s i then (1 : Int) else 0 := by
  have he : 0<(CoalitionOrientedGraphCompiler.compile left right lp rp (coefficient N)).length := by
    rw [CoalitionOrientedGraphCompiler.edge_count]
    omega
  have hw : ∀ i,tupleEquiv Int (weights N) i≠0 := by
    rw [weights_eq]
    exact CoalitionWeightClasses.weights_ne_zero _
      (lt_of_le_of_lt (Int.natCast_nonneg N) (coefficient_gt N))
  unfold ActualCoalitionParameters.decide parameters
  rw [ActualWeightedThresholdSemantics.decision_correct
    (CoalitionWeightClasses.graph left right lp rp (coefficient N))
    (CoalitionWeightClasses.classes left right lp rp (coefficient N)) he
    (base N M) (weights N) (threshold N M K) ys (base_valid N M)
    (base_gt_one N M) (base_gt_card N M) hw hy hcounts]
  rw [weights_eq,threshold_eq]
  exact CoalitionWeightClasses.score_threshold_equivalence left right lp rp (coefficient N) K
    (coefficient_gt N) (Int.natCast_nonneg K)

#print axioms weights_eq
#print axioms decision_independent_set
end SourceCountingReduction.ActualCoalitionParametersSemantics
