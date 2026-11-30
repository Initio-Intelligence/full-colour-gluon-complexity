import GluonHardness.ActualCountingSampleBatchSemantics
import GluonHardness.PhysicalQueryBitPromiseSupport
import GluonHardness.PhysicalEvaluatorPromise

/-! One fixed polynomial in each physical query's own particle count bounds
the complete counting batch, including all graph and subdivision samples.
The public kinematic promise leaves the requested precision unrestricted. -/
noncomputable section
namespace SourceCountingReduction.CountingPhysicalQueryBitPromise
open Turing.MultiTapeTM SubdivisionInterpolation VariableSubdivision
open ActualCoalitionEvaluatorSemantics CountingGlobalGraphCore
set_option maxHeartbeats 1500000

def bound : Polynomial Nat := Classical.choose PhysicalQueryBitPromise.primal_polynomial_bound

theorem score_bound {v e : Nat} (g : EdgeList v e) (classes : Fin e→Fin 7)
    (R : GraphRibbon g) (he : 0<e) (w : ActualClassedRecovery.Seven Int) (W n : Nat)
    (q : SharedPhysicalQuery.Query)
    (hq : q∈ActualClassedScoreEvaluator.queries ((data g classes R,(w,W)),n)) :
    (SharedPhysicalQueryRuntime.queryEncoding q).length≤bound.eval q.1.2.length := by
  unfold ActualClassedScoreEvaluator.queries at hq
  obtain ⟨qs,hqs,hq⟩ := List.mem_flatten.mp hq
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hqs
  exact PhysicalQueryBitPromise.sample_bound bound
    (Classical.choose_spec PhysicalQueryBitPromise.primal_polynomial_bound) g classes R he j q hq

theorem sample_bound {N M : Nat}
    (ι : (Fin M × Fin 2) ≃ (Fin N × Fin 3)) (r : Nat) (hr : 0<r) (k : Nat)
    (R : GraphRibbon (graph ι r hr)) (he : 0<edgeCount N M r)
    (q : SharedPhysicalQuery.Query)
    (hq : q∈ActualCountingScoreParameters.queries ((N,M,r,k),data (graph ι r hr) (classes r) R)) :
    (SharedPhysicalQueryRuntime.queryEncoding q).length≤bound.eval q.1.2.length :=
  score_bound (graph ι r hr) (classes r) R he _ _ _ q hq

theorem batch_bound {N M : Nat}
    (ι : (Fin M × Fin 2) ≃ (Fin N × Fin 3)) (k : Nat)
    (R : ∀i : Fin (2*M+1),GraphRibbon (graph ι (i.val+1) (by omega)))
    (he : ∀i : Fin (2*M+1),0<edgeCount N M (i.val+1))
    (datas : List EncodedCoalition.Output)
    (hd : ∀i : Fin (2*M+1),datas.getD i.val ActualCountingSampleBatch.emptyData=
      data (graph ι (i.val+1) (by omega)) (classes (i.val+1)) (R i))
    (q : SharedPhysicalQuery.Query)
    (hq : q∈ActualCountingSampleBatch.queries ((N,M,k),datas)) :
    (SharedPhysicalQueryRuntime.queryEncoding q).length≤bound.eval q.1.2.length := by
  obtain ⟨i,hi,hq⟩ := List.mem_flatMap.mp hq
  have hi' : i<2*M+1 := List.mem_range.mp hi
  have hs : ActualCountingSampleBatch.sampleInput ((N,M,k),datas) i=
      ((N,M,i+1,k),data (graph ι (i+1) (by omega)) (classes (i+1)) (R ⟨i,hi'⟩)) := by
    simp only [ActualCountingSampleBatch.sampleInput,hd ⟨i,hi'⟩]
  rw [hs] at hq
  exact sample_bound ι (i+1) (by omega) k (R ⟨i,hi'⟩) (he ⟨i,hi'⟩) q hq

theorem batch_within {N M : Nat}
    (ι : (Fin M × Fin 2) ≃ (Fin N × Fin 3)) (k : Nat)
    (R : ∀i : Fin (2*M+1),GraphRibbon (graph ι (i.val+1) (by omega)))
    (he : ∀i : Fin (2*M+1),0<edgeCount N M (i.val+1))
    (datas : List EncodedCoalition.Output)
    (hd : ∀i : Fin (2*M+1),datas.getD i.val ActualCountingSampleBatch.emptyData=
      data (graph ι (i.val+1) (by omega)) (classes (i.val+1)) (R i))
    (q : SharedPhysicalQuery.Query)
    (hq : q∈ActualCountingSampleBatch.queries ((N,M,k),datas)) :
    PhysicalEvaluatorPromise.Within bound q :=
  (PhysicalEvaluatorPromise.kinematicSize_le_query_size q).trans
    (batch_bound ι k R he datas hd q hq)

#print axioms score_bound
#print axioms batch_within
end SourceCountingReduction.CountingPhysicalQueryBitPromise
