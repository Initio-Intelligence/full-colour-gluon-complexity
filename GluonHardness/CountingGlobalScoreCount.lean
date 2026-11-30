import GluonHardness.CountingGlobalGraphSeparation
import GluonHardness.CountingGlobalColorFiberEquiv
import GluonHardness.ActualCountingNormalizationSemantics

/-! Exact target-score count of the actual numbered global graph equals its
network sample. This closes the shared-vertex counting identity; constructing
the global planar ribbon and its native physical-query compiler remains separate. -/
noncomputable section
namespace CountingGlobalScoreCount
open CountingGlobalGraphCore CountingGlobalGraphScore CountingGlobalColorFiber
open Color.MedialNetwork SubdivisionInterpolation CoalitionLocalGadget
set_option maxHeartbeats 1000000
attribute [local instance] Classical.propDecidable

theorem bonus_eq (w : Fin N → Fin 7 → Fin 64) :
    globalBonus w=(CubicIndependentMultiplicity.selectedCount (fun v=>decide (w v 0=w v 1)) : Int) := by
  simp only [globalBonus,eqWeight,CubicIndependentMultiplicity.selectedCount,
    Finset.card_filter,decide_eq_true_eq,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]

theorem target_iff (ι : (Fin M × Fin 2) ≃ (Fin N × Fin 3)) (r : Nat) (hr : 0<r)
    (c : VertexColors (vertexCount N M r)) (C : Int) (hC : (N : Int)<C) (k : Nat) :
    ClassedWeightEvaluation.weightedScore (graph ι r hr) (classes r) (CountingWheelGraph.weights C) c=
      C*CountingGlobalGraphSeparation.baseline N M r+k ↔
    Maximal r k (restrict ι r hr (numberedColorsEquiv N M r (Fin 64) c)) := by
  rw [CountingGlobalGraphSeparation.target_iff ι r hr c C hC k,bonus_eq]
  have hp : restrict ι r hr (numberedColorsEquiv N M r (Fin 64) c)=
      (wheels (pull c),chains (pull c),strips ι r hr (pull c)) := rfl
  rw [hp]
  unfold CountingGlobalColorFiber.Maximal
  simp only [Int.natCast_inj]

def scoreCount (ι : (Fin M × Fin 2) ≃ (Fin N × Fin 3)) (r : Nat) (hr : 0<r)
    (C : Int) (k : Nat) : Nat :=
  WeightedScoreCounting.count
    (ClassedWeightEvaluation.weightedScore (graph ι r hr) (classes r) (CountingWheelGraph.weights C))
    (C*CountingGlobalGraphSeparation.baseline N M r+k)

theorem count_eq_card (ι : (Fin M × Fin 2) ≃ (Fin N × Fin 3)) (r : Nat) (hr : 0<r)
    (C : Int) (hC : (N : Int)<C) (k : Nat) :
    scoreCount ι r hr C k=Fintype.card (NumberedGlobalFiber ι r hr k) := by
  unfold scoreCount WeightedScoreCounting.count
  rw [←Fintype.card_subtype]
  apply Fintype.card_congr
  exact Equiv.subtypeEquiv (Equiv.refl _) (fun c=>target_iff ι r hr c C hC k)

theorem count_eq_sample (ι : (Fin M × Fin 2) ≃ (Fin N × Fin 3)) (r : Nat) (hr : 0<r)
    (C : Int) (hC : (N : Int)<C) (k : Nat) :
    (scoreCount ι r hr C k : Rat)=CountingNetworkSamples.sample (wheelBoundary ι) k r := by
  rw [count_eq_card ι r hr C hC k]
  exact numbered_card_sample ι r hr k

/-- Concrete target-score counts suffice for the executed independent-set
counter; no abstract network-sample identity remains in this premise. -/
theorem recover_correct (ι : (Fin M × Fin 2) ≃ (Fin N × Fin 3))
    (C : Int) (hC : (N : Int)<C) (k : Nat) (counts : List Nat)
    (hc : ∀i : Fin (2*M+1),counts.getD i.val 0=
      scoreCount ι (i.val+1) (by omega) C k) :
    SourceCountingReduction.ActualCountingNormalization.recover ((N,M,k),counts)=
      CountingWheelPartition.independentCount ι k := by
  apply SourceCountingReduction.ActualCountingNormalization.recover_correct
    ι (wheelBoundary ι) (wheelBoundary_state ι) k counts
  intro i
  rw [hc i,count_eq_sample ι (i.val+1) (by omega) C hC k]

#print axioms count_eq_sample
#print axioms recover_correct
end CountingGlobalScoreCount
