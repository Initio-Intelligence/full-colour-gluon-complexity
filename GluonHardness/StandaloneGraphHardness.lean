import GluonHardness.GraphMixerBatch
import GluonHardness.PromisedCountingPhysicalHardness

namespace SourceCountingReduction.StandaloneGraphHardness
open Turing.MultiTapeTM Cslib.Logic.PL Cslib.Complexity GraphBatchComposition GraphMixerBatch
open EncodedClosedGraphQueries RationalInterpolationRuntime
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000

def inputs (φ : CNF ℕ) : List ActualCountingSampleBatch.Input :=
  if (ActualSATCubicCounting.compile φ).1=0 then [] else [ActualCountingSATBatch.compile EncodedCountingGlobalRotation.compile φ]

def finish (x : CNF ℕ × List ℕ) : ℕ := if (ActualSATCubicCounting.compile x.1).1=0
  then ActualCountingEmptyBranch.recover x.1 else ActualSATCubicCounting.postprocess (x.1,x.2.headD 0)

attribute [local irreducible] EncodedCountingGlobalRotation.compile ActualSATCubicCounting.compile
  ActualCountingSATBatch.compile ActualSATCubicCounting.postprocess ActualCountingEmptyBranch.recover

theorem inputs_time : ComputableInPolyTime inputs encCNF (encList ActualCountingSampleBatch.inputEncoding) := by
  have hn := CountingSATComposition.vertexCount_polytime
  have hc := ActualCountingSATBatch.compile_polytime _ EncodedCountingGlobalRotation.compile_polytime
  unfold inputs; fun_prop

theorem finish_time : ComputableInPolyTime finish (encPair encCNF (encList encNat)) encNat := by
  have hn := CountingSATComposition.vertexCount_polytime.comp (ComputableInPolyTime.fst encCNF (encList encNat))
  have he := ActualCountingEmptyBranch.recover_polytime.comp (ComputableInPolyTime.fst encCNF (encList encNat))
  have hc := ActualSATCubicCounting.postprocess_polytime
  unfold finish; fun_prop

def reduction (sq : Bool) : Reduction encCNF encNat := many (mixer sq) inputs finish inputs_time finish_time

attribute [local irreducible] SATPlanarCubicSource.fromSAT EncodedSATCountingBatchInput.incidence
  EncodedCountingGlobalGraphBatch.datas CountingSATRotationBridge.ribbon mixer

theorem correct (sq : Bool) (f : Query → Fraction) (φ : CNF ℕ)
    (hf : ∀ q∈(reduction sq).ask φ,Accurate sq q (f q)) :
    (reduction sq).run f φ=SharpSAT φ := by
  by_cases hz : (ActualSATCubicCounting.compile φ).1=0
  · simpa only [reduction,many,inputs,finish,if_pos hz] using ActualCountingEmptyBranch.recover_correct φ hz
  let rot := EncodedCountingGlobalRotation.compile
  have hc := PromisedCountingPhysicalHardness.rotation_correct
  have hm : (mixer sq).run f (ActualCountingSATBatch.compile rot φ)=
      CNFOrderedCountingGraph.count (ActualSATCubicCounting.compile φ).1 (ActualSATCubicCounting.compile φ).2.1
        (ActualSATCubicCounting.compile φ).2.2 := by
    rw [←EncodedSATCountingBatchInput.count_eq_graph φ]
    let ι := EncodedSATCountingBatchInput.incidence φ
    have hg : ∀ q∈(mixer sq).ask (ActualCountingSATBatch.compile rot φ),Accurate sq q (f q) := by
      intro q hq; apply hf q
      change q∈(inputs φ).flatMap (mixer sq).ask
      exact List.mem_flatMap.mpr ⟨_,by simp [inputs,hz,rot],hq⟩
    unfold ActualCountingSATBatch.compile at hg ⊢
    rw [EncodedSATCountingBatchInput.compile_eq] at hg ⊢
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
    exact result sq f ι k R (CountingSATRotationBridge.source_positive φ hz)
      (EncodedCountingGlobalGraphBatch.datas rot ((EncodedCoalitionInputSemantics.input ι),k)) hd hg
  change finish (φ,(inputs φ).map ((mixer sq).run f))=_
  simp only [finish,inputs,if_neg hz,List.map_cons,List.map_nil,List.headD_cons]
  rw [show EncodedCountingGlobalRotation.compile=rot from rfl,hm]
  exact ActualSATCubicCounting.postprocess_correct φ

theorem sharpSAT (sq : Bool) (f : Query → Fraction) (hf : ∀ q,Accurate sq q (f q))
    (ht : ComputableInPolyTime f queryEnc fractionEncoding) : ComputableInPolyTime SharpSAT encCNF encNat := by
  have he : (reduction sq).run f=SharpSAT := funext (fun φ => correct sq f φ (fun q _ => hf q))
  rw [←he]; exact uniform _ f ht

theorem sharpP_subset_FP (sq : Bool) (f : Query → Fraction) (hf : ∀ q,Accurate sq q (f q))
    (ht : ComputableInPolyTime f queryEnc fractionEncoding) {A : Type} (enc : A ↪ List Bool) :
    SharpP enc⊆ExactCountingClasses.FP enc := ExactCountingClasses.SharpP_subset_FP_of_SharpSAT (sharpSAT sq f hf ht) enc

end SourceCountingReduction.StandaloneGraphHardness
