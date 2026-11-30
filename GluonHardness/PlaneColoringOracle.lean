import GluonHardness.GraphMixerBatch

namespace SourceCountingReduction.PlaneColoringOracle
open Turing.MultiTapeTM Color SubdivisionInterpolation VariableSubdivision RationalInterpolationRuntime
open EncodedSubdivisionEnumeration GraphScoreBatch

set_option maxHeartbeats 1600000
attribute [local irreducible] ActualCoalitionEvaluator.sampleGraph ActualScoreCounting.recoverNat
  ActualClassedScoreEvaluator.decoderInput ActualClassedRecovery.sampleCount

abbrev Input := EncodedSubdivision.Output
abbrev encoding := EncodedSubdivisionRuntime.outputEncoding

/-- The oracle receives the vertex count, the literal endpoint list, and a rotation table. -/
def table {v e} {g : EdgeList v e} (R : GraphRibbon g) : Input :=
  (v,edgeValues g,sourceTable R.rotation)

def Correct (f : Input → ℕ) := ∀ {v e} (g : EdgeList v e) (R : GraphRibbon g),
  (∃ χ : Fin v → Bool,∀ j,χ (g.left j)≠χ (g.right j)) → f (table R)=properColoringCount g

def reply (f : Input → ℕ) (d : EncodedCoalition.Output) (j : ℕ) : Fraction :=
  ((f (ActualCoalitionEvaluator.sampleGraph d j):ℤ),1)

theorem sample (f : Input → ℕ) (hf : Correct f) {v e} (g : EdgeList v e) (classes : Fin e → Fin 7)
    (R : GraphRibbon g) (j : ℕ) : value (reply f (ActualCoalitionEvaluatorSemantics.data g classes R) j)=
      (ClassedSubdivision.count g classes (e+1) (j+1):ℚ) := by
  let n := fun i => 2*((j+1)*(e+1)^(classes i).val)-1
  have hn (i : Fin e) : n i%2=1 := by
    have : 0<(j+1)*(e+1)^(classes i).val := by positivity
    dsimp [n]; omega
  have hc := hf (explicitGraph g n) (explicitRibbon R n) (BipartiteMedialQueries.subdivision g n hn)
  change f (table (explicitRibbon R n))=_ at hc
  unfold reply
  rw [ActualCoalitionEvaluatorSemantics.sampleGraph_eq]
  change value ((f (table (explicitRibbon R n)):ℤ),1)=_
  rw [hc,explicit_count]
  simp only [value,Int.cast_natCast,Int.cast_one,div_one]
  exact_mod_cast VariableSubdivision.classed_count g classes (e+1) (j+1) (by omega) (by omega)

def requests (x : ActualClassedScoreEvaluator.Input) : List Input :=
  (List.range (ActualClassedRecovery.sampleCount x.1.1.2.1.length)).map (ActualCoalitionEvaluator.sampleGraph x.1.1)

theorem requests_time : ComputableInPolyTime requests ActualClassedScoreEvaluator.inputEncoding (encList encoding) := by
  have hg : ComputableInPolyTime (fun z : ActualClassedScoreEvaluator.Input×ℕ => (z.1.1.1,z.2))
      (encPair ActualClassedScoreEvaluator.inputEncoding encUnary) ActualCoalitionEvaluatorRuntime.sampleEncoding := by fun_prop
  have ht := ActualClassedRecoveryRuntime.sampleCount_polytime
  unfold requests; apply ComputableInPolyTime.mapWithInput (encA:=encUnary)
  · fun_prop
  · exact ActualCoalitionEvaluatorRuntime.sampleGraph_polytime.comp hg

def score (f : Input → ℕ) (x : ActualClassedScoreEvaluator.Input) :=
  ActualScoreCounting.recoverNat (ActualClassedScoreEvaluator.decoderInput x
    ((requests x).map (fun q => ((f q:ℤ),1))))

theorem score_time (f : Input → ℕ) (hf : ComputableInPolyTime f encoding encNat) :
    ComputableInPolyTime (score f) ActualClassedScoreEvaluator.inputEncoding encNat := by
  have hv := (ComputableInPolyTime.intBin_natCast.comp hf).prod
    (ComputableInPolyTime.const (encIn:=encoding) (encOut:=encIntBin) (1:ℤ))
  have hm := (ComputableInPolyTime.of_tidy (ComputableTidilyInPolyTime.map hv.tidy)).comp requests_time
  exact (ActualScoreCounting.recoverNat_polytime.comp ActualClassedScoreEvaluator.decoderInput_polytime).comp
    ((ComputableInPolyTime.id' (encIn:=ActualClassedScoreEvaluator.inputEncoding)).prod hm)

theorem score_correct (f : Input → ℕ) (hf : Correct f) {v e} (g : EdgeList v e) (classes : Fin e → Fin 7)
    (R : GraphRibbon g) (he : 0<e) (w : ActualClassedRecovery.Seven ℤ) (W k : ℕ)
    (hw : ∀ i,-(W:ℤ)≤ActualClassedRecovery.tupleEquiv ℤ w i ∧ ActualClassedRecovery.tupleEquiv ℤ w i≤W)
    (hne : ∀ i,ActualClassedRecovery.tupleEquiv ℤ w i≠0) :
    score f ((ActualCoalitionEvaluatorSemantics.data g classes R,(w,W)),k)=
      WeightedScoreCounting.count (ClassedWeightEvaluation.weightedScore g classes (ActualClassedRecovery.tupleEquiv ℤ w))
        ((k:ℤ)-(e*W)) := by
  let d := ActualCoalitionEvaluatorSemantics.data g classes R
  have hl : d.2.1.length=e := by simp [d,ActualCoalitionEvaluatorSemantics.data,edgeValues]
  have h := ActualScoreCountingSemantics.recoverNat_count g classes he w W hw hne
    (fun i => reply f d i.val) (fun _ => one_ne_zero) (fun i => sample f hf g classes R i.val) k
  unfold score requests
  change ActualScoreCounting.recoverNat (ActualClassedScoreEvaluator.decoderInput ((d,(w,W)),k)
    (((List.range (ActualClassedRecovery.sampleCount d.2.1.length)).map (ActualCoalitionEvaluator.sampleGraph d)).map _))=_
  rw [List.map_map]
  rw [hl]
  rw [EncodedCoalitionGraphSemantics.map_range]
  simpa only [ActualClassedScoreEvaluator.decoderInput,hl,d,ActualCoalitionEvaluatorSemantics.data,
    edgeValues,List.length_ofFn,ActualScoreCountingSemantics.parameters,reply,Function.comp_def] using h

end SourceCountingReduction.PlaneColoringOracle
