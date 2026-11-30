import GluonHardness.RandomizedCoalitionBudgets

/-! The actual seeded evaluator is bounded-error whenever accuracy on its finite
query support determines the answer. Query-specific tape padding, independent
blocks, and the union bound have all been connected to the literal program. -/
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SourceCountingReduction.RandomizedCoalitionCorrect
open Cslib.Complexity Turing.MultiTapeTM RationalInterpolationRuntime PhysicalAccuracyExtension
open RandomizedCoalitionBudgets Finset
attribute [local instance] Classical.propDecidable
attribute [local irreducible] ActualCoalitionQuerySupport.queries ActualCoalitionEvaluator.decide SeededPhysicalMedian.evaluate

theorem fixed_repetitions {Q : Type} [Fintype Q]
    (F : SharedPhysicalQuery.Query × List Bool → Fraction) (query : Q → SharedPhysicalQuery.Query)
    (B r : Nat) (hr : r=24*(Fintype.card Q+1))
    (hgood : ∀q,2*2^B≤3*(univ.filter (fun s : Fin B → Bool=>Accurate (query q) (F (query q,List.ofFn s)))).card) :
    3*(univ.filter (fun tape : Fin (2*r*B) → Bool=>∃q,
      ¬Accurate (query q) (SeededPhysicalMedian.evaluate F ((r,B,List.ofFn tape),query q)))).card≤
        2^(2*r*B) := by
  subst r
  exact PhysicalMedianBatch.tape_batch_one_third F query B hgood

theorem correct_count_local (F : SharedPhysicalQuery.Query × List Bool → Fraction) (p : Polynomial Nat)
    (x : ActualCoalitionEvaluator.Input) (b : Bool)
    (hF : ∀q∈ActualCoalitionQuerySupport.queries x,
      2*2^(RandomizedPhysicalEvaluator.coinCount p q)≤3*(univ.filter
        (fun tape : Fin (RandomizedPhysicalEvaluator.coinCount p q) → Bool=>
          Accurate q (F (q,List.ofFn tape)))).card)
    (hspec : ∀f : SharedPhysicalQuery.Query → Fraction,
      (∀q∈ActualCoalitionQuerySupport.queries x,Accurate q (f q)) → ActualCoalitionEvaluator.decide f x=b) :
    2*2^(coins p x)≤3*(univ.filter (fun tape : Fin (coins p x) → Bool=>
      decide F p (x,List.ofFn tape)=b)).card := by
  classical
  let qs := ActualCoalitionQuerySupport.queries x
  have hg (i : Fin qs.length) :
      2*2^(blockSize p x)≤3*(univ.filter (fun s : Fin (blockSize p x) → Bool=>
        Accurate (qs.get i) (RandomizedPhysicalEvaluator.padded F p (qs.get i,List.ofFn s)))).card :=
    SeededMedianTapeSemantics.padded_good
      (blockSize_sufficient p x _ (List.get_mem qs i))
      (fun bits=>Accurate (qs.get i) (F (qs.get i,bits)))
      (hF (qs.get i) (List.get_mem qs i))
  have hb := fixed_repetitions (RandomizedPhysicalEvaluator.padded F p)
    (fun i : Fin qs.length=>qs.get i) (blockSize p x) (repeats x)
    (by simp only [Fintype.card_fin,repeats,qs]) hg
  have hb' : 3*(univ.filter (fun tape : Fin (coins p x) → Bool=>∃i : Fin qs.length,
    ¬Accurate (qs.get i) (SeededPhysicalMedian.evaluate (RandomizedPhysicalEvaluator.padded F p)
      ((repeats x,blockSize p x,List.ofFn tape),qs.get i)))).card≤2^(coins p x) := by
    convert hb using 2
    congr 1
    ext tape
    simp only [mem_filter,mem_univ,true_and]
    all_goals rfl
  have hc : (univ.filter (fun tape : Fin (coins p x) → Bool=>decide F p (x,List.ofFn tape)≠b)).card≤
      (univ.filter (fun tape : Fin (coins p x) → Bool=>∃i : Fin qs.length,
        ¬Accurate (qs.get i) (SeededPhysicalMedian.evaluate (RandomizedPhysicalEvaluator.padded F p)
          ((repeats x,blockSize p x,List.ofFn tape),qs.get i)))).card := by
    apply card_le_card
    intro tape ht
    simp only [mem_filter,mem_univ,true_and] at ht ⊢
    by_contra hn
    push Not at hn
    apply ht
    apply hspec
    intro q hq
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hq
    exact hn ⟨i,hi⟩
  have herr := (Nat.mul_le_mul_left 3 hc).trans hb'
  have hsum := card_filter_add_card_filter_not (s:=(univ : Finset (Fin (coins p x) → Bool)))
    (fun tape=>decide F p (x,List.ofFn tape)=b)
  simp only [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] at hsum
  have hsum' :
      (univ.filter (fun tape : Fin (coins p x) → Bool=>decide F p (x,List.ofFn tape)=b)).card +
      (univ.filter (fun tape : Fin (coins p x) → Bool=>decide F p (x,List.ofFn tape)≠b)).card =
      2^(coins p x) := by
    convert hsum using 2 <;> apply congrArg Finset.card <;> ext tape <;>
      simp only [mem_filter,mem_univ,true_and]
  omega

/-- The global evaluator contract is a sufficient special case of support accuracy. -/
theorem correct_count (F : SharedPhysicalQuery.Query × List Bool → Fraction) (p : Polynomial Nat)
    (hF : RandomizedPhysicalEvaluator.Correct F p) (x : ActualCoalitionEvaluator.Input) (b : Bool)
    (hspec : ∀f : SharedPhysicalQuery.Query → Fraction,
      (∀q∈ActualCoalitionQuerySupport.queries x,Accurate q (f q)) → ActualCoalitionEvaluator.decide f x=b) :
    2*2^(coins p x)≤3*(univ.filter (fun tape : Fin (coins p x) → Bool=>
      decide F p (x,List.ofFn tape)=b)).card :=
  correct_count_local F p x b (fun q _=>hF q) hspec

end SourceCountingReduction.RandomizedCoalitionCorrect
