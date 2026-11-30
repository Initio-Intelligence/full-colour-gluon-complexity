import GluonHardness.StandaloneGraphHardness

namespace SourceCountingReduction.StandaloneGraphQueryPromise
open Turing.MultiTapeTM Cslib.Logic.PL GraphBatchComposition EncodedClosedGraphQueries
open Color MedialNetwork VariableSubdivision SubdivisionInterpolation EncodedMedialTableSemantics
open GraphMixerBatch GraphScoreBatch CountingGlobalGraphCore
set_option maxHeartbeats 1500000

/-- Every requested table represents an actual color-ordered bipartite cubic multigraph,
and its requested precision is exactly the signed or squared budget for that graph. -/
def Legal (sq : Bool) (q : Query) : Prop :=
  ∃ (v e : ℕ) (G : ClosedColorGraph.CubicGraph v e) (c : Fin e → Fin 3),
    q=((v,EncodedColoredWordSemantics.edgeTable G c),budget sq v) ∧
    (∀ i j,c (G.incidence (i,j)).1=j) ∧ BipartiteGadget.IsBipartite G

theorem sample (sq : Bool) {v e} (g : EdgeList v e) (classes : Fin e → Fin 7)
    (R : GraphRibbon g) (j : ℕ) :
    ∀ q∈batch sq (GraphOracleColorCount.sampleInput (ActualCoalitionEvaluatorSemantics.data g classes R) j).1,
      Legal sq q := by
  let n := fun i => 2*((j+1)*(e+1)^(classes i).val)-1
  have hn (i : Fin e) : n i%2=1 := by
    have : 0<(j+1)*(e+1)^(classes i).val := by positivity
    dsimp [n]; omega
  obtain ⟨χ,hχ⟩ := BipartiteMedialQueries.subdivision g n hn
  let S := EncodedSubdivisionEnumeration.explicitRibbon R n
  have hinput : GraphOracleColorCount.sampleInput (ActualCoalitionEvaluatorSemantics.data g classes R) j=
      (((∑ i,(n i+1)),rotationTable S.rotation),v+∑ i,n i) := by
    simp only [GraphOracleColorCount.sampleInput,ActualCoalitionEvaluatorSemantics.sampleGraph_eq,
      ActualCoalitionEvaluator.physicalInput,EncodedSubdivisionEnumeration.edgeValues,List.length_ofFn,
      ActualCoalitionEvaluatorSemantics.sourceTable_eq]
    rfl
  rw [hinput]
  intro q hq
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hq
  exact ⟨_,_,_,_,query_eq sq S.rotation i,EdgeColoredGadget.colorOrderedGraph_port_labels _,
    BipartiteMedialQueries.colors _ _ (BipartiteMedialQueries.medial S χ hχ) i⟩

theorem score_legal (sq : Bool) {v e} (g : EdgeList v e) (classes : Fin e → Fin 7)
    (R : GraphRibbon g) (param : ActualClassedRecovery.Seven ℤ × ℕ) (k : ℕ) :
    ∀ q∈(score sq).ask ((ActualCoalitionEvaluatorSemantics.data g classes R,param),k),Legal sq q := by
  intro q hq
  obtain ⟨a,ha,hq⟩ := List.mem_flatMap.mp hq
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
  rw [primal_ask] at hq
  exact sample sq g classes R j q hq

theorem step_legal (sq : Bool) {N M} (ι : (Fin M×Fin 2) ≃ (Fin N×Fin 3))
    (r : ℕ) (hr : 0<r) (k : ℕ) (R : GraphRibbon (graph ι r hr)) :
    ∀ q∈(scoreStep sq).ask ((N,M,r,k),ActualCoalitionEvaluatorSemantics.data (graph ι r hr) (classes r) R),
      Legal sq q := by
  apply score_legal

theorem mixer_legal (sq : Bool) {N M} (ι : (Fin M×Fin 2) ≃ (Fin N×Fin 3)) (k : ℕ)
    (R : ∀ i : Fin (2*M+1),GraphRibbon (graph ι (i.val+1) (by omega)))
    (ds : List EncodedCoalition.Output)
    (hd : ∀ i : Fin (2*M+1),ds.getD i.val ActualCountingSampleBatch.emptyData=
      ActualCoalitionEvaluatorSemantics.data (graph ι (i.val+1) (by omega)) (classes (i.val+1)) (R i)) :
    ∀ q∈(mixer sq).ask ((N,M,k),ds),Legal sq q := by
  intro q hq
  obtain ⟨a,ha,hq⟩ := List.mem_flatMap.mp hq
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ha
  let i : Fin (2*M+1) := ⟨j,List.mem_range.mp hj⟩
  change q∈(scoreStep sq).ask ((N,M,j+1,k),ds.getD j ActualCountingSampleBatch.emptyData) at hq
  rw [hd i] at hq
  exact step_legal sq ι _ (by omega) k (R i) q hq

attribute [local irreducible] SATPlanarCubicSource.fromSAT EncodedSATCountingBatchInput.incidence
  EncodedCountingGlobalGraphBatch.datas CountingSATRotationBridge.ribbon mixer
  EncodedCountingGlobalRotation.compile ActualSATCubicCounting.compile

theorem all_queries (sq : Bool) (φ : CNF ℕ) : ∀ q∈(StandaloneGraphHardness.reduction sq).ask φ,Legal sq q := by
  intro q hq
  obtain ⟨a,ha,hq⟩ := List.mem_flatMap.mp hq
  change a∈StandaloneGraphHardness.inputs φ at ha
  unfold StandaloneGraphHardness.inputs at ha
  split at ha
  · simp at ha
  · simp only [List.mem_singleton] at ha
    subst a
    let ι := EncodedSATCountingBatchInput.incidence φ
    let R := fun i : Fin (2*(SATPlanarCubicSource.fromSAT φ).2.1.length+1) =>
      CountingSATRotationBridge.ribbon φ (i.val+1) (by omega)
    let k := (SATPlanarCubicSource.fromSAT φ).2.2
    let t := (EncodedCoalitionInputSemantics.input ι).2
    let rot := EncodedCountingGlobalRotation.compile
    have hc := PromisedCountingPhysicalHardness.rotation_correct
    have ht (d) : t.getD (finProdFinEquiv d).val (0,0)=((ι d).1.val,(ι d).2.val) := by
      have hh := EncodedSATCountingBatchInput.incidence_lookup φ d
      rw [EncodedSATCountingBatchInput.compile_eq] at hh
      exact hh
    have hd := EncodedCountingGlobalGraphBatch.datas_actual ι k t ht rot R
      (fun i => CountingSATRotationBridge.length rot hc φ (i.val+1) (by omega))
      (fun i => CountingSATRotationBridge.lookup rot hc φ (i.val+1) (by omega))
    change q∈(mixer sq).ask (ActualCountingSATBatch.compile rot φ) at hq
    unfold ActualCountingSATBatch.compile at hq
    rw [EncodedSATCountingBatchInput.compile_eq] at hq
    exact mixer_legal sq ι k R (EncodedCountingGlobalGraphBatch.datas rot ((EncodedCoalitionInputSemantics.input ι),k)) hd q hq

theorem promised (sq : Bool) (f : Query → RationalInterpolationRuntime.Fraction)
    (hf : ∀ q,Legal sq q → Accurate sq q (f q))
    (ht : ComputableInPolyTime f queryEnc RationalInterpolationRuntime.fractionEncoding)
    {X : Type} (enc : X ↪ List Bool) : ExactCountingClasses.FP enc=Cslib.Complexity.SharpP enc := by
  apply ExactCountingClasses.FP_eq_SharpP_of_SharpSAT _ enc
  let R := StandaloneGraphHardness.reduction sq
  have hh : R.run f=Cslib.Complexity.SharpSAT := funext (fun φ =>
    StandaloneGraphHardness.correct sq f φ (fun q hq => hf q (all_queries sq φ q hq)))
  rw [←hh]; exact uniform R f ht

end SourceCountingReduction.StandaloneGraphQueryPromise
