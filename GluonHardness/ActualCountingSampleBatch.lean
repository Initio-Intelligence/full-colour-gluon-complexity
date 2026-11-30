import GluonHardness.ActualCountingScoreParameters

/-! One literal batch of all mixer samples, followed by exact normalization.
A full graph-data list is compiler output. Every physical query is collected
into one finite support, enabling shared amplification for the whole output. -/
namespace SourceCountingReduction.ActualCountingSampleBatch
open Turing.MultiTapeTM RationalInterpolationRuntime
set_option maxHeartbeats 1500000
abbrev Input := ActualCountingNormalization.Parameters × List EncodedCoalition.Output
abbrev inputEncoding := encPair ActualCountingNormalization.parametersEncoding
  (encList EncodedCoalitionRuntime.outputEncoding)

def emptyData : EncodedCoalition.Output := (0,([],([],[])))
def sampleInput (x : Input) (i : Nat) : ActualCountingScoreParameters.Input :=
  ((x.1.1,x.1.2.1,i+1,x.1.2.2),x.2.getD i emptyData)
def answers (f : SharedPhysicalQuery.Query → Fraction) (x : Input) : List Nat :=
  (List.range (2*x.1.2.1+1)).map (fun i=>ActualCountingScoreParameters.count f (sampleInput x i))
def recover (f : SharedPhysicalQuery.Query → Fraction) (x : Input) : Nat :=
  ActualCountingNormalization.recover (x.1,answers f x)
def queries (x : Input) : List SharedPhysicalQuery.Query :=
  (List.range (2*x.1.2.1+1)).flatMap (fun i=>ActualCountingScoreParameters.queries (sampleInput x i))

@[fun_prop] theorem sampleInput_polytime : ComputableInPolyTime
    (fun z : Input×Nat=>sampleInput z.1 z.2) (encPair inputEncoding encUnary)
    ActualCountingScoreParameters.inputEncoding := by unfold sampleInput; fun_prop

theorem answers_polytime (f : SharedPhysicalQuery.Query → Fraction)
    (hf : ComputableInPolyTime f SharedPhysicalQueryRuntime.queryEncoding fractionEncoding) :
    ComputableInPolyTime (answers f) inputEncoding (encList encNat) := by
  unfold answers
  apply ComputableInPolyTime.mapWithInput (encA:=encUnary)
  · fun_prop
  · exact (ActualCountingScoreParameters.count_polytime f hf).comp sampleInput_polytime

theorem recover_polytime (f : SharedPhysicalQuery.Query → Fraction)
    (hf : ComputableInPolyTime f SharedPhysicalQueryRuntime.queryEncoding fractionEncoding) :
    ComputableInPolyTime (recover f) inputEncoding encNat :=
  ActualCountingNormalization.recover_polytime.comp
    ((ComputableInPolyTime.fst _ _).prod (answers_polytime f hf))

@[fun_prop] theorem queries_polytime : ComputableInPolyTime queries inputEncoding
    (encList SharedPhysicalQueryRuntime.queryEncoding) := by
  unfold queries
  apply ComputableInPolyTime.of_tidy
  apply ComputableTidilyInPolyTime.flatMapWithInput (encA:=encUnary)
  · exact (show ComputableInPolyTime (fun x : Input=>List.range (2*x.1.2.1+1))
      inputEncoding (encList encUnary) by fun_prop).tidy
  · exact (ActualCountingScoreParameters.queries_polytime.comp sampleInput_polytime).tidy

theorem queries_mem (x : Input) (i : Nat) (hi : i<2*x.1.2.1+1) (q : SharedPhysicalQuery.Query)
    (hq : q∈ActualCountingScoreParameters.queries (sampleInput x i)) : q∈queries x := by
  exact List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,hq⟩

theorem answers_ofFn (f : SharedPhysicalQuery.Query → Fraction) (x : Input) :
    answers f x=List.ofFn (fun i : Fin (2*x.1.2.1+1)=>
      ActualCountingScoreParameters.count f (sampleInput x i.val)) := by
  apply List.ext_getElem
  · simp [answers]
  · intro i hi hj
    simp only [answers,List.getElem_map,List.getElem_range,List.getElem_ofFn]

theorem recover_congr (x : Input) (f h : SharedPhysicalQuery.Query → Fraction)
    (he : ∀q∈queries x,f q=h q) : recover f x=recover h x := by
  unfold recover
  apply congrArg ActualCountingNormalization.recover
  apply congrArg (fun ys : List Nat => (x.1,ys))
  unfold answers
  apply List.map_congr_left
  intro i hi
  unfold ActualCountingScoreParameters.count
  apply ActualClassedScoreEvaluator.count_congr
  intro q hq
  exact he q (queries_mem x i (List.mem_range.mp hi) q hq)

attribute [local irreducible] ActualClassedScoreEvaluator.count ActualCountingScoreParameters.prepare

theorem score_parameterized_polytime {P : Type} (encP : P↪List Bool)
    (F : P×SharedPhysicalQuery.Query→Fraction)
    (hF : ComputableInPolyTime F (encPair encP SharedPhysicalQueryRuntime.queryEncoding) fractionEncoding) :
    ComputableInPolyTime (fun z : P×ActualCountingScoreParameters.Input=>
      ActualCountingScoreParameters.count (fun q=>F (z.1,q)) z.2)
      (encPair encP ActualCountingScoreParameters.inputEncoding) encNat := by
  have harg : ComputableInPolyTime
      (fun z : P×ActualCountingScoreParameters.Input => (z.1,ActualCountingScoreParameters.prepare z.2))
      (encPair encP ActualCountingScoreParameters.inputEncoding)
      (encPair encP ActualClassedScoreEvaluator.inputEncoding) :=
    (ComputableInPolyTime.fst _ _).prod
      (ActualCountingScoreParameters.prepare_polytime.comp (ComputableInPolyTime.snd _ _))
  exact (ActualClassedScoreEvaluator.count_parameterized_polytime encP F hF).comp harg

theorem recover_parameterized_polytime {P : Type} (encP : P↪List Bool)
    (F : P×SharedPhysicalQuery.Query→Fraction)
    (hF : ComputableInPolyTime F (encPair encP SharedPhysicalQueryRuntime.queryEncoding) fractionEncoding) :
    ComputableInPolyTime (fun z : P×Input=>recover (fun q=>F (z.1,q)) z.2)
      (encPair encP inputEncoding) encNat := by
  have ha : ComputableInPolyTime (fun z : P×Input=>answers (fun q=>F (z.1,q)) z.2)
      (encPair encP inputEncoding) (encList encNat) := by
    unfold answers
    apply ComputableInPolyTime.mapWithInput (encA:=encUnary)
    · fun_prop
    · have harg : ComputableInPolyTime (fun z : (P×Input)×Nat => (z.1.2,z.2))
          (encPair (encPair encP inputEncoding) encUnary) (encPair inputEncoding encUnary) := by fun_prop
      have hs : ComputableInPolyTime (fun z : (P×Input)×Nat=>sampleInput z.1.2 z.2)
          (encPair (encPair encP inputEncoding) encUnary) ActualCountingScoreParameters.inputEncoding :=
        sampleInput_polytime.comp harg
      have hp : ComputableInPolyTime (fun z : (P×Input)×Nat => z.1.1)
          (encPair (encPair encP inputEncoding) encUnary) encP := by fun_prop
      exact (score_parameterized_polytime encP F hF).comp (hp.prod hs)
  have hp : ComputableInPolyTime (fun z : P×Input=>z.2.1)
      (encPair encP inputEncoding) ActualCountingNormalization.parametersEncoding := by fun_prop
  exact ActualCountingNormalization.recover_polytime.comp (hp.prod ha)

#print axioms recover_polytime
#print axioms queries_polytime
#print axioms recover_parameterized_polytime
end SourceCountingReduction.ActualCountingSampleBatch
