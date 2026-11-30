import GluonHardness.PhysicalMedianBatch

/-! Exact function outputs from finitely many amplified physical queries.
The result applies to natural-number counts as well as decision bits. It is
only the success-probability theorem; runtime and the exact reduction remain
separate obligations for each concrete program. -/
noncomputable section
namespace SourceCountingReduction.RandomizedExactFunctionRecovery
open RationalInterpolationRuntime PhysicalAccuracyExtension Finset
set_option maxHeartbeats 1000000
attribute [local instance] Classical.propDecidable

def evaluate {β : Type*} (run : (SharedPhysicalQuery.Query → Fraction) → β)
    (F : SharedPhysicalQuery.Query × List Bool → Fraction) (r B : Nat) (tape : List Bool) : β :=
  run (fun q => SeededPhysicalMedian.evaluate F ((r,B,tape),q))

/-- If simultaneous accurate replies force an exact output, the literal
median-based program returns that exact output on at least two thirds of
uniform tapes. No Boolean conversion or zero-test loses the count. -/
theorem correct_count {Q : Type} {β : Type*} [Fintype Q]
    (query : Q → SharedPhysicalQuery.Query)
    (run : (SharedPhysicalQuery.Query → Fraction) → β) (answer : β)
    (F : SharedPhysicalQuery.Query × List Bool → Fraction) (B : Nat)
    (hgood : ∀ q, 2*2^B ≤ 3*(univ.filter (fun s : Fin B → Bool =>
      Accurate (query q) (F (query q,List.ofFn s)))).card)
    (hspec : ∀ f : SharedPhysicalQuery.Query → Fraction,
      (∀ q, Accurate (query q) (f (query q))) → run f = answer) :
    2*2^(2*(24*(Fintype.card Q+1))*B) ≤
      3*(univ.filter (fun tape : Fin (2*(24*(Fintype.card Q+1))*B) → Bool =>
        evaluate run F (24*(Fintype.card Q+1)) B (List.ofFn tape) = answer)).card := by
  classical
  let r := 24*(Fintype.card Q+1)
  let K := 2*r*B
  have hb := PhysicalMedianBatch.tape_batch_one_third F query B hgood
  have hb' : 3*(univ.filter (fun tape : Fin K → Bool => ∃ q,
      ¬Accurate (query q) (SeededPhysicalMedian.evaluate F ((r,B,List.ofFn tape),query q)))).card ≤ 2^K := by
    exact hb
  have he : (univ.filter (fun tape : Fin K → Bool =>
      evaluate run F r B (List.ofFn tape) ≠ answer)).card ≤
      (univ.filter (fun tape : Fin K → Bool => ∃ q,
        ¬Accurate (query q) (SeededPhysicalMedian.evaluate F ((r,B,List.ofFn tape),query q)))).card := by
    apply card_le_card
    intro tape ht
    simp only [mem_filter,mem_univ,true_and] at ht ⊢
    by_contra hn
    push Not at hn
    exact ht (hspec _ hn)
  have herr := (Nat.mul_le_mul_left 3 he).trans hb'
  have hsum := card_filter_add_card_filter_not (s := (univ : Finset (Fin K → Bool)))
    (fun tape => evaluate run F r B (List.ofFn tape) = answer)
  simp only [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] at hsum
  have hsum' :
      (univ.filter (fun tape : Fin K → Bool => evaluate run F r B (List.ofFn tape) = answer)).card +
      (univ.filter (fun tape : Fin K → Bool => evaluate run F r B (List.ofFn tape) ≠ answer)).card = 2^K := by
    convert hsum using 2 <;> apply congrArg Finset.card <;> ext tape <;>
      simp only [mem_filter,mem_univ,true_and]
  change 2*2^K ≤ 3*(univ.filter (fun tape : Fin K → Bool =>
    evaluate run F r B (List.ofFn tape) = answer)).card
  omega

#print axioms evaluate
#print axioms correct_count
end SourceCountingReduction.RandomizedExactFunctionRecovery
