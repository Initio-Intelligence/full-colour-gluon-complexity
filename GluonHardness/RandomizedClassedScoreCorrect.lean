import GluonHardness.RandomizedClassedScoreEvaluator
import GluonHardness.RandomizedExactFunctionRecovery
import GluonHardness.ExactCountingClasses

/-! Whole-output success probability for the literal randomized score counter.
Only physical accuracy on the actual finite support is required. No #SAT
source reduction or momentum-bit promise is asserted in this module. -/
noncomputable section
namespace SourceCountingReduction.RandomizedClassedScoreEvaluator
open Turing.MultiTapeTM RationalInterpolationRuntime PhysicalAccuracyExtension Finset
open ActualClassedScoreEvaluator (Input queries)
set_option maxHeartbeats 1000000
attribute [local instance] Classical.propDecidable
attribute [local irreducible] ActualClassedScoreEvaluator.queries ActualClassedScoreEvaluator.count
  SeededPhysicalMedian.evaluate count

theorem correct_count_local (F : SharedPhysicalQuery.Query×List Bool→Fraction) (p : Polynomial Nat)
    (x : Input) (answer : Nat)
    (hF : ∀q∈queries x,2*2^(RandomizedPhysicalEvaluator.coinCount p q)≤3*(univ.filter
      (fun tape : Fin (RandomizedPhysicalEvaluator.coinCount p q)→Bool=>Accurate q (F (q,List.ofFn tape)))).card)
    (hspec : ∀f : SharedPhysicalQuery.Query→Fraction,
      (∀q∈queries x,Accurate q (f q)) → ActualClassedScoreEvaluator.count f x=answer) :
    2*2^(coins p x)≤3*(univ.filter (fun tape : Fin (coins p x)→Bool=>count F p (x,List.ofFn tape)=answer)).card := by
  let qs := queries x
  have hg (i : Fin qs.length) :
      2*2^(blockSize p x)≤3*(univ.filter (fun s : Fin (blockSize p x)→Bool=>
        Accurate (qs.get i) (RandomizedPhysicalEvaluator.padded F p (qs.get i,List.ofFn s)))).card :=
    SeededMedianTapeSemantics.padded_good (blockSize_sufficient p x _ (List.get_mem qs i))
      (fun bits=>Accurate (qs.get i) (F (qs.get i,bits))) (hF _ (List.get_mem qs i))
  have hs : ∀f : SharedPhysicalQuery.Query→Fraction,
      (∀i : Fin qs.length,Accurate (qs.get i) (f (qs.get i))) →
      ActualClassedScoreEvaluator.count f x=answer := by
    intro f hf
    apply hspec f
    intro q hq
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hq
    exact hf ⟨i,hi⟩
  have hh := RandomizedExactFunctionRecovery.correct_count (fun i : Fin qs.length=>qs.get i)
    (fun f=>ActualClassedScoreEvaluator.count f x) answer (RandomizedPhysicalEvaluator.padded F p)
    (blockSize p x) hg hs
  let K := 2*(24*(Fintype.card (Fin qs.length)+1))*blockSize p x
  have hr : 24*(Fintype.card (Fin qs.length)+1)=repeats x := by
    simp only [Fintype.card_fin,repeats,qs]
  have hK : K=coins p x := by dsimp only [K,coins]; rw [hr]
  have hh' : 2*2^K≤3*(univ.filter (fun tape : Fin K→Bool=>count F p (x,List.ofFn tape)=answer)).card := by
    convert hh using 2
    congr 1
    ext tape
    simp only [mem_filter,mem_univ,true_and]
    have hev := congrArg (fun r=>ActualClassedScoreEvaluator.count
      (fun q=>SeededPhysicalMedian.evaluate (RandomizedPhysicalEvaluator.padded F p)
        ((r,blockSize p x,List.ofFn tape),q)) x) hr
    simpa only [count,RandomizedExactFunctionRecovery.evaluate] using
      (iff_of_eq (congrArg (fun z=>z=answer) hev.symm))
  have transfer (m n : Nat) (hm : m=n) (P : List Bool→Prop) :
      (2*2^m≤3*(univ.filter (fun tape : Fin m→Bool=>P (List.ofFn tape))).card) →
      (2*2^n≤3*(univ.filter (fun tape : Fin n→Bool=>P (List.ofFn tape))).card) := by
    subst n
    exact id
  have hf := transfer K (coins p x) hK (fun bits=>count F p (x,bits)=answer)
  have hb := hf (by
    convert hh' using 2
    congr 1
    ext tape
    simp only [mem_filter,mem_univ,true_and])
  convert hb using 2
  congr 1
  ext tape
  simp only [mem_filter,mem_univ,true_and]

theorem score_correct_count {v e : Nat} (g : SubdivisionInterpolation.EdgeList v e)
    (classes : Fin e→Fin 7) (R : VariableSubdivision.GraphRibbon g) (he : 0<e)
    (w : ActualClassedRecovery.Seven Int) (W n : Nat)
    (hw : ∀i,-(W : Int)≤ActualClassedRecovery.tupleEquiv Int w i ∧ ActualClassedRecovery.tupleEquiv Int w i≤W)
    (hne : ∀i,ActualClassedRecovery.tupleEquiv Int w i≠0)
    (F : SharedPhysicalQuery.Query×List Bool→Fraction) (p : Polynomial Nat)
    (hF : ∀q∈queries ((ActualCoalitionEvaluatorSemantics.data g classes R,(w,W)),n),
      2*2^(RandomizedPhysicalEvaluator.coinCount p q)≤3*(univ.filter
        (fun tape : Fin (RandomizedPhysicalEvaluator.coinCount p q)→Bool=>Accurate q (F (q,List.ofFn tape)))).card) :
    let x : Input := ((ActualCoalitionEvaluatorSemantics.data g classes R,(w,W)),n)
    2*2^(coins p x)≤3*(univ.filter (fun tape : Fin (coins p x)→Bool=>count F p (x,List.ofFn tape)=
      WeightedScoreCounting.count (ClassedWeightEvaluation.weightedScore g classes (ActualClassedRecovery.tupleEquiv Int w))
        ((n : Int)-(e*W)))).card := by
  apply correct_count_local F p _ _ hF
  exact fun f hf=>ActualClassedScoreEvaluator.count_correct_local g classes R he w W n hw hne f hf

/-- A family with native compilation and exact finite-support semantics has an
exact FBPP program. This interface does not assert such a compiler for #SAT. -/
theorem composed_mem_FBPP {α : Type} (enc : α↪List Bool) (compile : α→Input) (answer : α→Nat)
    (hc : ComputableInPolyTime compile enc inputEncoding)
    (F : SharedPhysicalQuery.Query×List Bool→Fraction) (p : Polynomial Nat)
    (hFtime : ComputableInPolyTime F SeededPhysicalMedian.evaluatorEncoding fractionEncoding)
    (hF : ∀a,∀q∈queries (compile a),2*2^(RandomizedPhysicalEvaluator.coinCount p q)≤3*(univ.filter
      (fun tape : Fin (RandomizedPhysicalEvaluator.coinCount p q)→Bool=>Accurate q (F (q,List.ofFn tape)))).card)
    (hspec : ∀a,∀f : SharedPhysicalQuery.Query→Fraction,
      (∀q∈queries (compile a),Accurate q (f q)) → ActualClassedScoreEvaluator.count f (compile a)=answer a) :
    answer∈ExactCountingClasses.FBPP enc := by
  apply ExactCountingClasses.mem_FBPP_of_variable_budget enc answer (fun a=>coins p (compile a))
    (fun z : α×List Bool=>count F p (compile z.1,z.2)) ((coins_polytime p).comp hc)
  · exact (count_polytime F p hFtime).comp
      ((hc.comp (ComputableInPolyTime.fst enc encBits)).prod (ComputableInPolyTime.snd enc encBits))
  · intro a
    exact correct_count_local F p (compile a) (answer a) (hF a) (hspec a)

#print axioms correct_count_local
#print axioms score_correct_count
#print axioms composed_mem_FBPP
end SourceCountingReduction.RandomizedClassedScoreEvaluator
