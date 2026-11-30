import GluonHardness.PlaneColoringOracle
import GluonHardness.StandaloneGraphHardness

namespace SourceCountingReduction.BipartitePlaneCountingHardness
open Turing.MultiTapeTM Cslib.Logic.PL Cslib.Complexity CountingGlobalGraphCore VariableSubdivision
open PlaneColoringOracle
open StandaloneGraphHardness (inputs finish inputs_time finish_time)
open GraphMixerBatch (samples samples_time)
set_option maxHeartbeats 1500000

def step (f : Input → ℕ) (x : ActualCountingScoreParameters.Input) := score f (ActualCountingScoreParameters.prepare x)
theorem step_correct (f : Input → ℕ) (hf : Correct f) {N M} (ι : (Fin M×Fin 2) ≃ (Fin N×Fin 3))
    (r : ℕ) (hr : 0<r) (k : ℕ) (R : GraphRibbon (graph ι r hr)) (he : 0<edgeCount N M r) :
    step f ((N,M,r,k),ActualCoalitionEvaluatorSemantics.data (graph ι r hr) (classes r) R)=
      CountingGlobalScoreCount.scoreCount ι r hr ((N+1:ℕ):ℤ) k := by
  let d := ActualCoalitionEvaluatorSemantics.data (graph ι r hr) (classes r) R
  have hl : d.2.1.length=edgeCount N M r := by simp [d,ActualCoalitionEvaluatorSemantics.data,EncodedSubdivisionEnumeration.edgeValues]
  let W := ActualCountingScoreParameters.weightBound N
  let K := ActualCountingScoreParameters.target N M r k
  have hp : ActualCountingScoreParameters.prepare ((N,M,r,k),d)=
      ((d,(ActualCoalitionParameters.weights N,W)),edgeCount N M r*W+K) := by
    simp only [ActualCountingScoreParameters.prepare,hl,W,K]
  change score f (ActualCountingScoreParameters.prepare ((N,M,r,k),d))=_
  rw [hp]
  have h := score_correct f hf _ (classes r) R he _ W (edgeCount N M r*W+K)
    (ActualCountingScoreParameters.weights_bound N) (ActualCountingScoreParameters.weights_nonzero N)
  rw [ActualCountingScoreParameters.weights_eq] at h
  simpa only [K,Nat.cast_add,Nat.cast_mul,add_sub_cancel_left,ActualCountingScoreParameters.target_value,
    CountingGlobalScoreCount.scoreCount] using h


def mixer (f : Input → ℕ) (x : ActualCountingSampleBatch.Input) :=
  ActualCountingNormalization.recover (x.1,(samples x).map (step f))

theorem result (f : Input → ℕ) (hf : Correct f) {N M} (ι : (Fin M×Fin 2) ≃ (Fin N×Fin 3))
    (k : ℕ) (R : ∀ i : Fin (2*M+1),GraphRibbon (graph ι (i.val+1) (by omega))) (hN : 0<N)
    (ds : List EncodedCoalition.Output)
    (hd : ∀ i : Fin (2*M+1),ds.getD i.val ActualCountingSampleBatch.emptyData=
      ActualCoalitionEvaluatorSemantics.data (graph ι (i.val+1) (by omega)) (classes (i.val+1)) (R i)) :
    mixer f ((N,M,k),ds)=CountingWheelPartition.independentCount ι k := by
  let x : ActualCountingSampleBatch.Input := ((N,M,k),ds)
  change ActualCountingNormalization.recover ((N,M,k),(samples x).map (step f))=_
  apply CountingGlobalScoreCount.recover_correct ι ((N+1:ℕ):ℤ) (by simp)
  intro i
  have hs : samples x=List.ofFn (fun i : Fin (2*M+1) => ActualCountingSampleBatch.sampleInput x i.val) :=
    EncodedCoalitionGraphSemantics.map_range _ _
  have he : ActualCountingSampleBatch.sampleInput x i.val=
      ((N,M,i.val+1,k),ActualCoalitionEvaluatorSemantics.data (graph ι (i.val+1) (by omega)) (classes (i.val+1)) (R i)) := by
    simp only [x,ActualCountingSampleBatch.sampleInput,hd i]
  rw [hs,List.map_ofFn,List.getD_ofFn_of_lt _ i.isLt,Function.comp_apply,he]
  exact step_correct f hf ι _ (by omega) k (R i) (ActualCountingSampleBatch.edgeCount_pos hN M _)

def solve (f : Input → ℕ) (φ : CNF ℕ) := finish (φ,(inputs φ).map (mixer f))

attribute [local irreducible] ActualCountingScoreParameters.prepare score ActualCountingNormalization.recover
  inputs finish samples

theorem solve_time (f : Input → ℕ) (hf : ComputableInPolyTime f encoding encNat) :
    ComputableInPolyTime (solve f) encCNF encNat := by
  have hs := (score_time f hf).comp ActualCountingScoreParameters.prepare_polytime
  have hm := (ComputableInPolyTime.of_tidy (ComputableTidilyInPolyTime.map hs.tidy)).comp samples_time
  have hmix : ComputableInPolyTime (mixer f) ActualCountingSampleBatch.inputEncoding encNat :=
    ActualCountingNormalization.recover_polytime.comp ((ComputableInPolyTime.fst ActualCountingNormalization.parametersEncoding
      (encList EncodedCoalitionRuntime.outputEncoding)).prod hm)
  have hsat := (ComputableInPolyTime.of_tidy (ComputableTidilyInPolyTime.map hmix.tidy)).comp inputs_time
  exact finish_time.comp ((ComputableInPolyTime.id' (encIn:=encCNF)).prod hsat)

attribute [local irreducible] SATPlanarCubicSource.fromSAT EncodedSATCountingBatchInput.incidence
  EncodedCountingGlobalGraphBatch.datas CountingSATRotationBridge.ribbon mixer
  EncodedCountingGlobalRotation.compile ActualSATCubicCounting.compile ActualSATCubicCounting.postprocess
theorem recovers (f : Input → ℕ) (hf : Correct f) (φ : CNF ℕ) :
    solve f φ=SharpSAT φ := by
  by_cases hz : (ActualSATCubicCounting.compile φ).1=0
  · simpa only [solve,inputs,finish,if_pos hz] using ActualCountingEmptyBranch.recover_correct φ hz
  let rot := EncodedCountingGlobalRotation.compile
  have hc := PromisedCountingPhysicalHardness.rotation_correct
  have hm : mixer f (ActualCountingSATBatch.compile rot φ)=
      CNFOrderedCountingGraph.count (ActualSATCubicCounting.compile φ).1 (ActualSATCubicCounting.compile φ).2.1
        (ActualSATCubicCounting.compile φ).2.2 := by
    rw [←EncodedSATCountingBatchInput.count_eq_graph φ]
    let ι := EncodedSATCountingBatchInput.incidence φ
    unfold ActualCountingSATBatch.compile
    rw [EncodedSATCountingBatchInput.compile_eq]
    let R := fun i : Fin (2*(SATPlanarCubicSource.fromSAT φ).2.1.length+1) =>
      CountingSATRotationBridge.ribbon φ (i.val+1) (by omega)
    let k := (SATPlanarCubicSource.fromSAT φ).2.2
    let t := (EncodedCoalitionInputSemantics.input ι).2
    have ht (d) : t.getD (finProdFinEquiv d).val (0,0)=((ι d).1.val,(ι d).2.val) := by
      have hh := EncodedSATCountingBatchInput.incidence_lookup φ d
      rw [EncodedSATCountingBatchInput.compile_eq] at hh
      exact hh
    have hd := EncodedCountingGlobalGraphBatch.datas_actual ι k t ht rot R
      (fun i => CountingSATRotationBridge.length rot hc φ (i.val+1) (by omega))
      (fun i => CountingSATRotationBridge.lookup rot hc φ (i.val+1) (by omega))
    exact result f hf ι k R (CountingSATRotationBridge.source_positive φ hz)
      (EncodedCountingGlobalGraphBatch.datas rot ((EncodedCoalitionInputSemantics.input ι),k)) hd
  change finish (φ,(inputs φ).map (mixer f))=_
  simp only [finish,inputs,if_neg hz,List.map_cons,List.map_nil,List.headD_cons]
  rw [show EncodedCountingGlobalRotation.compile=rot from rfl,hm]
  exact ActualSATCubicCounting.postprocess_correct φ


theorem hardness (f : Input → ℕ) (hf : Correct f) (ht : ComputableInPolyTime f encoding encNat)
    {X : Type} (enc : X ↪ List Bool) : ExactCountingClasses.FP enc=SharpP enc := by
  apply ExactCountingClasses.FP_eq_SharpP_of_SharpSAT _ enc
  rw [←show solve f=SharpSAT from funext (recovers f hf)]
  exact solve_time f ht

end SourceCountingReduction.BipartitePlaneCountingHardness
