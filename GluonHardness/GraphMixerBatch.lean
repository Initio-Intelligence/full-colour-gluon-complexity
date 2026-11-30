import GluonHardness.GraphScoreBatch
import GluonHardness.ActualCountingSampleBatchSemantics

namespace SourceCountingReduction.GraphMixerBatch
open Turing.MultiTapeTM GraphBatchComposition EncodedClosedGraphQueries RationalInterpolationRuntime
open CountingGlobalGraphCore VariableSubdivision GraphScoreBatch
set_option maxHeartbeats 1200000

def scoreStep (sq : Bool) := pre (score sq) ActualCountingScoreParameters.prepare ActualCountingScoreParameters.prepare_polytime

theorem step_correct (sq : Bool) (f : Query → Fraction) {N M} (ι : (Fin M×Fin 2) ≃ (Fin N×Fin 3))
    (r : ℕ) (hr : 0<r) (k : ℕ) (R : GraphRibbon (graph ι r hr)) (he : 0<edgeCount N M r)
    (hf : ∀ q∈(scoreStep sq).ask ((N,M,r,k),ActualCoalitionEvaluatorSemantics.data (graph ι r hr) (classes r) R),
      Accurate sq q (f q)) :
    (scoreStep sq).run f ((N,M,r,k),ActualCoalitionEvaluatorSemantics.data (graph ι r hr) (classes r) R)=
      CountingGlobalScoreCount.scoreCount ι r hr ((N+1:ℕ):ℤ) k := by
  let d := ActualCoalitionEvaluatorSemantics.data (graph ι r hr) (classes r) R
  have hl : d.2.1.length=edgeCount N M r := by simp [d,ActualCoalitionEvaluatorSemantics.data,EncodedSubdivisionEnumeration.edgeValues]
  let W := ActualCountingScoreParameters.weightBound N
  let K := ActualCountingScoreParameters.target N M r k
  have hp : ActualCountingScoreParameters.prepare ((N,M,r,k),d)=
      ((d,(ActualCoalitionParameters.weights N,W)),edgeCount N M r*W+K) := by
    simp only [ActualCountingScoreParameters.prepare,hl,W,K]
  change ∀q∈(score sq).ask (ActualCountingScoreParameters.prepare ((N,M,r,k),d)),_ at hf
  change (score sq).run f (ActualCountingScoreParameters.prepare ((N,M,r,k),d))=_
  rw [hp] at hf ⊢
  have h := GraphScoreBatch.correct sq f _ (classes r) R he _ W _
    (ActualCountingScoreParameters.weights_bound N) (ActualCountingScoreParameters.weights_nonzero N) hf
  rw [ActualCountingScoreParameters.weights_eq] at h
  simpa only [K,Nat.cast_add,Nat.cast_mul,add_sub_cancel_left,ActualCountingScoreParameters.target_value,
    CountingGlobalScoreCount.scoreCount] using h

def samples (x : ActualCountingSampleBatch.Input) :=
  (List.range (2*x.1.2.1+1)).map (ActualCountingSampleBatch.sampleInput x)

theorem samples_time : ComputableInPolyTime samples ActualCountingSampleBatch.inputEncoding
    (encList ActualCountingScoreParameters.inputEncoding) := by
  unfold samples; apply ComputableInPolyTime.mapWithInput (encA:=encUnary)
  · fun_prop
  · exact ActualCountingSampleBatch.sampleInput_polytime

def mixer (sq : Bool) : Reduction ActualCountingSampleBatch.inputEncoding encNat :=
  many (scoreStep sq) samples (fun z => ActualCountingNormalization.recover (z.1.1,z.2))
    samples_time (ActualCountingNormalization.recover_polytime.comp (show ComputableInPolyTime
      (fun z : ActualCountingSampleBatch.Input×List ℕ => (z.1.1,z.2))
      (encPair ActualCountingSampleBatch.inputEncoding (encList encNat)) ActualCountingNormalization.inputEncoding by fun_prop))

theorem result (sq : Bool) (f : Query → Fraction) {N M} (ι : (Fin M×Fin 2) ≃ (Fin N×Fin 3))
    (k : ℕ) (R : ∀ i : Fin (2*M+1),GraphRibbon (graph ι (i.val+1) (by omega))) (hN : 0<N)
    (ds : List EncodedCoalition.Output)
    (hd : ∀ i : Fin (2*M+1),ds.getD i.val ActualCountingSampleBatch.emptyData=
      ActualCoalitionEvaluatorSemantics.data (graph ι (i.val+1) (by omega)) (classes (i.val+1)) (R i))
    (hf : ∀ q∈(mixer sq).ask ((N,M,k),ds),Accurate sq q (f q)) :
    (mixer sq).run f ((N,M,k),ds)=CountingWheelPartition.independentCount ι k := by
  let x : ActualCountingSampleBatch.Input := ((N,M,k),ds)
  change ActualCountingNormalization.recover ((N,M,k),(samples x).map ((scoreStep sq).run f))=_
  apply CountingGlobalScoreCount.recover_correct ι ((N+1:ℕ):ℤ) (by simp)
  intro i
  have hs : samples x=List.ofFn (fun i : Fin (2*M+1) => ActualCountingSampleBatch.sampleInput x i.val) :=
    EncodedCoalitionGraphSemantics.map_range _ _
  have he : ActualCountingSampleBatch.sampleInput x i.val=
      ((N,M,i.val+1,k),ActualCoalitionEvaluatorSemantics.data (graph ι (i.val+1) (by omega)) (classes (i.val+1)) (R i)) := by
    simp only [x,ActualCountingSampleBatch.sampleInput,hd i]
  rw [hs,List.map_ofFn,List.getD_ofFn_of_lt _ i.isLt,Function.comp_apply,he]
  apply step_correct sq f ι _ (by omega) k (R i) (ActualCountingSampleBatch.edgeCount_pos hN M _)
  intro q hq; apply hf q; apply List.mem_flatMap.mpr
  refine ⟨ActualCountingSampleBatch.sampleInput x i.val,?_,?_⟩
  · change _∈samples x; rw [hs]; exact List.mem_ofFn.mpr ⟨i,rfl⟩
  · rwa [he]

end SourceCountingReduction.GraphMixerBatch
