import GluonHardness.GraphBatchComposition
import GluonHardness.GraphOracleColorCount
import GluonHardness.ActualCountingScoreParameters

namespace SourceCountingReduction.GraphScoreBatch
open Turing.MultiTapeTM GraphBatchComposition EncodedClosedGraphQueries RationalInterpolationRuntime
open Color VariableSubdivision SubdivisionInterpolation
set_option maxHeartbeats 1500000

def decodeFraction (sq : Bool) (z : GraphOracleColorCount.Input×List Fraction) : Fraction :=
  ((GraphOracleColorCount.decode sq z.1.1.1 z.1.2 z.2:ℤ),1)

theorem decode_time (sq : Bool) : ComputableInPolyTime (decodeFraction sq)
    (encPair GraphOracleColorCount.inputEnc (encList fractionEncoding)) fractionEncoding := by
  let enc := encPair GraphOracleColorCount.inputEnc (encList fractionEncoding)
  have harg : ComputableInPolyTime (fun z : GraphOracleColorCount.Input×List Fraction => ((z.1.1.1,z.1.2),z.2))
      enc (encPair (encPair encUnary encUnary) (encList fractionEncoding)) := by fun_prop
  exact (ComputableInPolyTime.intBin_natCast.comp ((GraphOracleColorCount.decode_time sq).comp harg)).prod (.const 1)

def primal (sq : Bool) : Reduction GraphOracleColorCount.inputEnc fractionEncoding :=
  many leaf (fun x => batch sq x.1) (decodeFraction sq)
    ((batch_time sq).comp (.fst _ _)) (decode_time sq)

theorem primal_sample (sq : Bool) (f : Query → Fraction) (d : EncodedCoalition.Output) (j : ℕ) :
    (primal sq).run f (GraphOracleColorCount.sampleInput d j)=GraphOracleColorCount.sample sq f d j := rfl

theorem primal_ask (sq : Bool) (x : GraphOracleColorCount.Input) : (primal sq).ask x=batch sq x.1 := by
  simp [primal,many,leaf,List.flatMap_singleton]

def shapes (x : ActualClassedScoreEvaluator.Input) : List GraphOracleColorCount.Input :=
  (List.range (ActualClassedRecovery.sampleCount x.1.1.2.1.length)).map (GraphOracleColorCount.sampleInput x.1.1)

attribute [local fun_prop] ActualCoalitionEvaluatorRuntime.physicalInput_polytime ActualClassedRecoveryRuntime.sampleCount_polytime
attribute [local irreducible] ActualCoalitionEvaluator.physicalInput ActualCoalitionEvaluator.sampleGraph
  ActualClassedRecovery.sampleCount ActualScoreCounting.recoverNat ActualClassedScoreEvaluator.decoderInput

theorem shapes_time : ComputableInPolyTime shapes ActualClassedScoreEvaluator.inputEncoding
    (encList GraphOracleColorCount.inputEnc) := by
  have hdata : ComputableInPolyTime (fun z : ActualClassedScoreEvaluator.Input×ℕ => (z.1.1.1,z.2))
      (encPair ActualClassedScoreEvaluator.inputEncoding encUnary) ActualCoalitionEvaluatorRuntime.sampleEncoding := by fun_prop
  unfold shapes; apply ComputableInPolyTime.mapWithInput (encA:=encUnary)
  · fun_prop
  · exact ActualCoalitionEvaluatorRuntime.physicalInput_polytime.comp
      (ActualCoalitionEvaluatorRuntime.sampleGraph_polytime.comp hdata)

def score (sq : Bool) : Reduction ActualClassedScoreEvaluator.inputEncoding encNat :=
  many (primal sq) shapes (fun z => ActualScoreCounting.recoverNat (ActualClassedScoreEvaluator.decoderInput z.1 z.2))
    shapes_time (ActualScoreCounting.recoverNat_polytime.comp ActualClassedScoreEvaluator.decoderInput_polytime)

theorem correct (sq : Bool) (f : Query → Fraction) {v e} (g : EdgeList v e) (classes : Fin e → Fin 7)
    (R : GraphRibbon g) (he : 0<e) (w : ActualClassedRecovery.Seven ℤ) (W k : ℕ)
    (hw : ∀ i,-(W:ℤ)≤ActualClassedRecovery.tupleEquiv ℤ w i ∧ ActualClassedRecovery.tupleEquiv ℤ w i≤W)
    (hne : ∀ i,ActualClassedRecovery.tupleEquiv ℤ w i≠0)
    (hf : ∀ q∈(score sq).ask ((ActualCoalitionEvaluatorSemantics.data g classes R,(w,W)),k),Accurate sq q (f q)) :
    (score sq).run f ((ActualCoalitionEvaluatorSemantics.data g classes R,(w,W)),k)=
      WeightedScoreCounting.count (ClassedWeightEvaluation.weightedScore g classes (ActualClassedRecovery.tupleEquiv ℤ w))
        ((k:ℤ)-(e*W)) := by
  let data := ActualCoalitionEvaluatorSemantics.data g classes R
  let x := ((data,(w,W)),k)
  have hl : data.2.1.length=e := by simp [data,ActualCoalitionEvaluatorSemantics.data,EncodedSubdivisionEnumeration.edgeValues]
  have hs : shapes x=List.ofFn (fun i : Fin (ActualClassedRecovery.sampleCount e) => GraphOracleColorCount.sampleInput data i.val) := by
    dsimp only [shapes,x]; rw [hl]; exact EncodedCoalitionGraphSemantics.map_range _ _
  have hq (i : Fin (ActualClassedRecovery.sampleCount e)) (q)
      (hq : q∈batch sq (GraphOracleColorCount.sampleInput data i.val).1) : Accurate sq q (f q) := by
    apply hf q; apply List.mem_flatMap.mpr
    refine ⟨GraphOracleColorCount.sampleInput data i.val,?_,?_⟩
    · change _∈shapes x; rw [hs]; exact List.mem_ofFn.mpr ⟨i,rfl⟩
    · rwa [primal_ask]
  have h := ActualScoreCountingSemantics.recoverNat_count g classes he w W hw hne
    (fun i => GraphOracleColorCount.sample sq f data i.val) (fun _ => one_ne_zero)
    (fun i => GraphOracleColorCount.sample_value sq f g classes R i.val (hq i)) k
  change ActualScoreCounting.recoverNat (ActualClassedScoreEvaluator.decoderInput x ((shapes x).map ((primal sq).run f)))=_
  rw [hs,List.map_ofFn]
  simp only [Function.comp_def,primal_sample]
  simpa only [ActualClassedScoreEvaluator.decoderInput,x,hl,data,ActualCoalitionEvaluatorSemantics.data,
    EncodedSubdivisionEnumeration.edgeValues,List.length_ofFn,ActualScoreCountingSemantics.parameters] using h

end SourceCountingReduction.GraphScoreBatch
