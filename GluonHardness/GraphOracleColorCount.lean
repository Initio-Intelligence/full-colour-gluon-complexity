import GluonHardness.EncodedClosedGraphQueries
import GluonHardness.SignedGraphColoringRecovery
import GluonHardness.BipartiteMedialQueries
import GluonHardness.ActualCoalitionEvaluatorSemantics

namespace SourceCountingReduction.GraphOracleColorCount
open Turing.MultiTapeTM EncodedClosedGraphQueries RationalInterpolationRuntime
open Color MedialNetwork MedialChromatic VariableSubdivision SubdivisionInterpolation
open EncodedMedialTableSemantics
set_option maxHeartbeats 1500000

def decode (sq : Bool) (m v : ℕ) (ys : List Fraction) :=
  if sq then SquaredGraphColoringRecovery.count m v ys else SignedGraphColoringRecovery.count m v ys

abbrev Input := Source×ℕ
abbrev inputEnc := encPair sourceEnc encUnary

def count (sq : Bool) (f : Query → Fraction) (x : Input) :=
  decode sq x.1.1 x.2 ((batch sq x.1).map f)

@[fun_prop] theorem decode_time (sq : Bool) : ComputableInPolyTime
    (fun z : (ℕ×ℕ)×List Fraction => decode sq z.1.1 z.1.2 z.2)
    (encPair (encPair encUnary encUnary) (encList fractionEncoding)) encNat := by
  cases sq
  · exact SignedGraphColoringRecovery.count_time
  · exact SquaredGraphColoringRecovery.count_polytime

theorem count_time (sq : Bool) (f : Query → Fraction) (hf : ComputableInPolyTime f queryEnc fractionEncoding) :
    ComputableInPolyTime (count sq f) inputEnc encNat := by
  have hys := (ComputableInPolyTime.of_tidy (ComputableTidilyInPolyTime.map hf.tidy)).comp
    ((batch_time sq).comp (ComputableInPolyTime.fst sourceEnc encUnary))
  have hd : ComputableInPolyTime (fun x : Input => (x.1.1,x.2)) inputEnc (encPair encUnary encUnary) := by fun_prop
  apply ((decode_time sq).comp (hd.prod hys)).of_enc_eq
  intro x; rfl

theorem eq_count (sq : Bool) (f : Query → Fraction) {v e} {g : EdgeList v e} (R : GraphRibbon g)
    (χ : Fin v → Bool) (hχ : ∀ j,χ (g.left j)≠χ (g.right j))
    (hf : ∀ q∈batch sq (e,rotationTable R.rotation),Accurate sq q (f q)) :
    count sq f ((e,rotationTable R.rotation),v)=properColoringCount g := by
  let σ := R.rotation
  let x := (e,rotationTable σ)
  have hb (i : ℕ) := BipartiteMedialQueries.colors _ _ (BipartiteMedialQueries.medial R χ hχ) i
  have h (i : Fin (size sq e)) := actual_reply sq σ i.val (hb i.val) _
    (hf (query sq x i.val) (List.mem_map.mpr ⟨i.val,List.mem_range.mpr i.isLt,rfl⟩))
  have hv : vertexCount σ=v := by simpa only [Fintype.card_fin] using Fintype.card_congr (primalVertexEquiv R)
  have hys : (batch sq x).map f=List.ofFn (fun i : Fin (size sq e) => f (query sq x i.val)) := by
    apply List.ext_getElem <;> simp [batch,x]
  change decode sq e v ((batch sq x).map f)=_
  rw [hys,←primal_count R]
  calc
    _ = decode sq e (vertexCount σ) (List.ofFn (fun i : Fin (size sq e) => f (query sq x i.val))) := congrArg (fun k => decode sq e k _) hv.symm
    _ = _ := by
      cases sq
      · have sz : size false e=GadgetSelection.queryCount e := EncodedPrimalQueriesSemantics.queryCount_eq _
        simp only [sz]
        apply SignedGraphColoringRecovery.count_correct σ R.euler _ (fun i => (h ⟨i.val,by simpa only [sz] using i.isLt⟩).1)
        intro i; simpa [exponent,budget] using (h ⟨i.val,by simpa only [sz] using i.isLt⟩).2
      · have sz : size true e=GadgetSelection.queryCount (2*e) := EncodedPrimalQueriesSemantics.queryCount_eq _
        simp only [sz]
        apply SquaredGraphColoringRecovery.count_correct σ R.euler _ (fun i => (h ⟨i.val,by simpa only [sz] using i.isLt⟩).1)
        intro i; simpa [exponent,budget] using (h ⟨i.val,by simpa only [sz] using i.isLt⟩).2

def sampleInput (data : EncodedCoalition.Output) (j : ℕ) :=
  ActualCoalitionEvaluator.physicalInput (ActualCoalitionEvaluator.sampleGraph data j)
def sample (sq : Bool) (f : Query → Fraction) (data : EncodedCoalition.Output) (j : ℕ) : Fraction :=
  ((count sq f (sampleInput data j):ℤ),1)

theorem sample_value (sq : Bool) (f : Query → Fraction) {v e} (g : EdgeList v e) (classes : Fin e → Fin 7)
    (R : GraphRibbon g) (j : ℕ)
    (hf : ∀ q∈batch sq (sampleInput (ActualCoalitionEvaluatorSemantics.data g classes R) j).1,Accurate sq q (f q)) :
    value (sample sq f (ActualCoalitionEvaluatorSemantics.data g classes R) j)=
      (ClassedSubdivision.count g classes (e+1) (j+1):ℚ) := by
  let n := fun i => 2*((j+1)*(e+1)^(classes i).val)-1
  have hn (i : Fin e) : n i%2=1 := by
    have : 0<(j+1)*(e+1)^(classes i).val := by positivity
    dsimp [n]; omega
  obtain ⟨χ,hχ⟩ := BipartiteMedialQueries.subdivision g n hn
  let S := EncodedSubdivisionEnumeration.explicitRibbon R n
  have hinput : sampleInput (ActualCoalitionEvaluatorSemantics.data g classes R) j=
      (((∑ i,(n i+1)),rotationTable S.rotation),v+∑ i,n i) := by
    simp only [sampleInput,ActualCoalitionEvaluatorSemantics.sampleGraph_eq,ActualCoalitionEvaluator.physicalInput,
      EncodedSubdivisionEnumeration.edgeValues,List.length_ofFn,ActualCoalitionEvaluatorSemantics.sourceTable_eq]
    rfl
  rw [hinput] at hf
  have h := eq_count sq f S χ hχ hf
  unfold sample; rw [hinput,h]; simp only [value,Int.cast_natCast,Int.cast_one,div_one]
  rw [EncodedSubdivisionEnumeration.explicit_count]
  exact_mod_cast VariableSubdivision.classed_count g classes (e+1) (j+1) (by omega) (by omega)

end SourceCountingReduction.GraphOracleColorCount
