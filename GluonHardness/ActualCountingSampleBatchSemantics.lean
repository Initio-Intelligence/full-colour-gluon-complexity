import GluonHardness.ActualCountingSampleBatch

/-! Exact batch correctness on one shared finite physical-query support.
The actual graph family and ribbon/data correspondence are explicit compiler
obligations; no independence between different sample successes is assumed. -/
namespace SourceCountingReduction.ActualCountingSampleBatch
open CountingGlobalGraphCore VariableSubdivision RationalInterpolationRuntime
set_option maxHeartbeats 1000000

theorem edgeCount_pos {N : Nat} (hN : 0<N) (M r : Nat) : 0<edgeCount N M r := by
  unfold edgeCount
  positivity

theorem recover_correct_local {N M : Nat}
    (ι : (Fin M × Fin 2) ≃ (Fin N × Fin 3)) (k : Nat)
    (R : ∀i : Fin (2*M+1),GraphRibbon (graph ι (i.val+1) (by omega)))
    (he : ∀i : Fin (2*M+1),0<edgeCount N M (i.val+1))
    (datas : List EncodedCoalition.Output)
    (hd : ∀i : Fin (2*M+1),datas.getD i.val emptyData=
      ActualCoalitionEvaluatorSemantics.data (graph ι (i.val+1) (by omega)) (classes (i.val+1)) (R i))
    (f : SharedPhysicalQuery.Query → Fraction)
    (hf : ∀q∈queries ((N,M,k),datas),PhysicalAccuracyExtension.Accurate q (f q)) :
    recover f ((N,M,k),datas)=CountingWheelPartition.independentCount ι k := by
  apply CountingGlobalScoreCount.recover_correct ι ((N+1 : Nat) : Int) (by simp) k
  intro i
  rw [answers_ofFn,List.getD_ofFn_of_lt _ i.isLt 0]
  have hs : sampleInput ((N,M,k),datas) i.val=
      ((N,M,i.val+1,k),ActualCoalitionEvaluatorSemantics.data
        (graph ι (i.val+1) (by omega)) (classes (i.val+1)) (R i)) := by
    simp only [sampleInput,hd i]
  rw [hs]
  apply ActualCountingScoreParameters.count_correct_local ι (i.val+1) (by omega) k (R i) (he i) f
  intro q hq
  apply hf q
  apply queries_mem ((N,M,k),datas) i.val i.isLt q
  rw [hs]
  exact hq

#print axioms edgeCount_pos
#print axioms recover_correct_local
end SourceCountingReduction.ActualCountingSampleBatch
