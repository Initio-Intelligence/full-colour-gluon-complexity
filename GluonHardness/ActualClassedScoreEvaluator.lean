import GluonHardness.ActualScoreCountingSemantics
import GluonHardness.ActualCoalitionEvaluatorSemantics
import GluonHardness.ActualCoalitionQuerySupport
import GluonHardness.PhysicalAccuracyExtension

/-! A literal physical-oracle program for exact score counts on a supplied
planar ribbon with seven edge classes. The supplied ribbon is the intermediate
graph input, not an extra physical-evaluator input. Source compilation and
the physical momentum-bit promise remain separate composition obligations. -/
namespace SourceCountingReduction.ActualClassedScoreEvaluator
open Turing.MultiTapeTM RationalInterpolationRuntime
open ActualClassedRecovery (Seven tupleEquiv sampleCount)
open SubdivisionInterpolation VariableSubdivision
set_option maxHeartbeats 1000000
attribute [local irreducible] ActualScoreCounting.recoverNat ActualPrimalRecovery.recover
  ActualCoalitionEvaluator.sampleGraph

abbrev Input := (EncodedCoalition.Output × (Seven Int × Nat)) × Nat
abbrev inputEncoding := encPair
  (encPair EncodedCoalitionRuntime.outputEncoding
    (encPair (ActualClassedRecoveryRuntime.sevenEncoding encIntUnary) encUnary)) encUnary

def decoderInput (x : Input) (ys : List Fraction) : ActualScoreCounting.Input :=
  let D := x.1.1.2.1.length*x.1.2.2
  ((x.2,((D,2*D),(x.1.2.1,x.1.1.2.2.1))),ys)

def count (f : SharedPhysicalQuery.Query → Fraction) (x : Input) : Nat :=
  ActualScoreCounting.recoverNat (decoderInput x (ActualCoalitionEvaluator.answers f x.1.1))

@[fun_prop] theorem decoderInput_polytime : ComputableInPolyTime
    (fun z : Input × List Fraction => decoderInput z.1 z.2)
    (encPair inputEncoding (encList fractionEncoding)) ActualScoreCounting.inputEncoding := by
  let enc := encPair inputEncoding (encList fractionEncoding)
  let encW := encPair (ActualClassedRecoveryRuntime.sevenEncoding encIntUnary) encUnary
  have hx : ComputableInPolyTime (fun z : Input×List Fraction=>z.1) enc inputEncoding := .fst _ _
  have hx1 := (ComputableInPolyTime.fst (encPair EncodedCoalitionRuntime.outputEncoding encW) encUnary).comp hx
  have hg := (ComputableInPolyTime.fst EncodedCoalitionRuntime.outputEncoding encW).comp hx1
  have hws := (ComputableInPolyTime.snd EncodedCoalitionRuntime.outputEncoding encW).comp hx1
  have hed := (ComputableInPolyTime.snd encUnary
    (encPair (encList EncodedCoalitionRuntime.pairEncoding)
      (encPair EncodedCoalitionRuntime.natListEncoding EncodedCoalitionRuntime.natListEncoding))).comp hg
  have hes := (ComputableInPolyTime.fst (encList EncodedCoalitionRuntime.pairEncoding)
    (encPair EncodedCoalitionRuntime.natListEncoding EncodedCoalitionRuntime.natListEncoding)).comp hed
  have hlen := (ComputableInPolyTime.length_list EncodedCoalitionRuntime.pairEncoding).comp hes
  have hW := (ComputableInPolyTime.snd (ActualClassedRecoveryRuntime.sevenEncoding encIntUnary) encUnary).comp hws
  have hd := ComputableInPolyTime.unary_mul.comp (hlen.prod hW)
  have h2 := ComputableInPolyTime.unary_mul.comp
    ((show ComputableInPolyTime (fun _ : Input×List Fraction=>2) enc encUnary from .const 2).prod hd)
  have hw := (ComputableInPolyTime.fst (ActualClassedRecoveryRuntime.sevenEncoding encIntUnary) encUnary).comp hws
  have hec := (ComputableInPolyTime.snd (encList EncodedCoalitionRuntime.pairEncoding)
    (encPair EncodedCoalitionRuntime.natListEncoding EncodedCoalitionRuntime.natListEncoding)).comp hed
  have hc := (ComputableInPolyTime.fst EncodedCoalitionRuntime.natListEncoding EncodedCoalitionRuntime.natListEncoding).comp hec
  have hn := (ComputableInPolyTime.snd (encPair EncodedCoalitionRuntime.outputEncoding encW) encUnary).comp hx
  have hy : ComputableInPolyTime (fun z : Input×List Fraction=>z.2) enc (encList fractionEncoding) := .snd _ _
  exact (hn.prod ((hd.prod h2).prod (hw.prod hc))).prod hy

theorem count_polytime (f : SharedPhysicalQuery.Query → Fraction)
    (hf : ComputableInPolyTime f SharedPhysicalQueryRuntime.queryEncoding fractionEncoding) :
    ComputableInPolyTime (count f) inputEncoding encNat := by
  have hg : ComputableInPolyTime (fun x : Input => x.1.1) inputEncoding
      EncodedCoalitionRuntime.outputEncoding := by fun_prop
  have ha := (ActualCoalitionEvaluatorRuntime.answers_polytime f hf).comp hg
  have hi := decoderInput_polytime.comp
    ((show ComputableInPolyTime (fun x : Input => x) inputEncoding inputEncoding from .id').prod ha)
  apply (ActualScoreCounting.recoverNat_polytime.comp hi).of_enc_eq
  intro x
  rfl

theorem count_correct {v e : Nat} (g : SubdivisionInterpolation.EdgeList v e)
    (classes : Fin e → Fin 7) (R : GraphRibbon g) (he : 0 < e)
    (w : Seven Int) (W n : Nat)
    (hw : ∀ i, -(W : Int) ≤ tupleEquiv Int w i ∧ tupleEquiv Int w i ≤ W)
    (hne : ∀ i, tupleEquiv Int w i ≠ 0)
    (f : SharedPhysicalQuery.Query → Fraction) (hc : ActualPrimalEvaluatorSemantics.Correct f) :
    count f ((ActualCoalitionEvaluatorSemantics.data g classes R,(w,W)),n) =
      WeightedScoreCounting.count (ClassedWeightEvaluation.weightedScore g classes (tupleEquiv Int w))
        ((n : Int)-(e*W)) := by
  unfold count
  rw [ActualCoalitionEvaluatorSemantics.answers_eq]
  have h := ActualScoreCountingSemantics.recoverNat_count g classes he w W hw hne
    (fun i => ActualCoalitionEvaluator.count f
      (ActualCoalitionEvaluator.sampleGraph (ActualCoalitionEvaluatorSemantics.data g classes R) i.val))
    (fun _ => by simp [ActualCoalitionEvaluator.count])
    (fun i => ActualCoalitionEvaluatorSemantics.count_value g classes R he i.val f hc) n
  simpa only [decoderInput,ActualCoalitionEvaluatorSemantics.data,
    EncodedSubdivisionEnumeration.edgeValues,List.length_ofFn,
    ActualScoreCountingSemantics.parameters] using h

def queries (x : Input) : List SharedPhysicalQuery.Query :=
  ((List.range (sampleCount x.1.1.2.1.length)).map
    (ActualCoalitionQuerySupport.sampleQueries x.1.1)).flatten

theorem count_congr (x : Input) (f h : SharedPhysicalQuery.Query → Fraction)
    (he : ∀ q ∈ queries x, f q = h q) : count f x = count h x := by
  unfold count
  apply congrArg ActualScoreCounting.recoverNat
  apply congrArg (decoderInput x)
  unfold ActualCoalitionEvaluator.answers
  apply List.map_congr_left
  intro j hj
  unfold ActualCoalitionEvaluator.count
  congr 1
  apply ActualCoalitionQuerySupport.primal_congr
  intro q hq
  apply he q
  simp only [queries,List.mem_flatten,List.mem_map]
  exact ⟨ActualCoalitionQuerySupport.sampleQueries x.1.1 j,⟨j,hj,rfl⟩,hq⟩

theorem queries_polytime : ComputableInPolyTime queries inputEncoding
    (encList SharedPhysicalQueryRuntime.queryEncoding) := by
  unfold queries
  fun_prop

theorem count_correct_local {v e : Nat} (g : SubdivisionInterpolation.EdgeList v e)
    (classes : Fin e → Fin 7) (R : GraphRibbon g) (he : 0 < e)
    (w : Seven Int) (W n : Nat)
    (hw : ∀ i, -(W : Int) ≤ tupleEquiv Int w i ∧ tupleEquiv Int w i ≤ W)
    (hne : ∀ i, tupleEquiv Int w i ≠ 0)
    (f : SharedPhysicalQuery.Query → Fraction)
    (hf : ∀q∈queries ((ActualCoalitionEvaluatorSemantics.data g classes R,(w,W)),n),
      PhysicalAccuracyExtension.Accurate q (f q)) :
    count f ((ActualCoalitionEvaluatorSemantics.data g classes R,(w,W)),n) =
      WeightedScoreCounting.count (ClassedWeightEvaluation.weightedScore g classes (tupleEquiv Int w))
        ((n : Int)-(e*W)) := by
  obtain ⟨h,hc,hh⟩ := PhysicalAccuracyExtension.extend _ f hf
  rw [count_congr _ f h (fun q hq=>(hh q hq).symm)]
  exact count_correct g classes R he w W n hw hne h hc

attribute [local irreducible] decoderInput EncodedPrimalQueries.compile
attribute [local fun_prop] ActualScoreCounting.recoverNat_polytime
  ActualPrimalRecoveryRuntime.recover_polytime PrimalQueryRuntime.compile_polytime

theorem count_parameterized_polytime {P : Type} (encP : P↪List Bool)
    (F : P×SharedPhysicalQuery.Query→Fraction)
    (hF : ComputableInPolyTime F (encPair encP SharedPhysicalQueryRuntime.queryEncoding) fractionEncoding) :
    ComputableInPolyTime (fun z : P×Input=>count (fun q=>F (z.1,q)) z.2)
      (encPair encP inputEncoding) encNat := by
  unfold count ActualCoalitionEvaluator.answers ActualCoalitionEvaluator.count
    ActualPrimalEvaluator.recover ActualPrimalEvaluator.replies
  fun_prop

#print axioms decoderInput_polytime
#print axioms count_polytime
#print axioms count_correct
#print axioms count_congr
#print axioms queries_polytime
#print axioms count_correct_local
#print axioms count_parameterized_polytime
end SourceCountingReduction.ActualClassedScoreEvaluator
