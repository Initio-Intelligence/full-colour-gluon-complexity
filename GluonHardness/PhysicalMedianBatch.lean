import GluonHardness.PhysicalMedianAccuracy
import GluonHardness.SeededMedianTapeSemantics

/-! Simultaneous physical accuracy for the actual rational median on a uniform
flat random tape. The same blocks can serve every fixed query: only marginal
single-query success and a finite union bound are required. -/
noncomputable section
namespace SourceCountingReduction.PhysicalMedianBatch
open RationalInterpolationRuntime PhysicalAccuracyExtension Finset Cslib
attribute [local instance] Classical.propDecidable

theorem error_bound {Q Ω : Type} [Fintype Q] [Fintype Ω] [DecidableEq Ω]
    (query : Q → SharedPhysicalQuery.Query) (g : Q → Ω → Fraction) (hv : ∀q a,(g q a).2≠0)
    (hgood : ∀q,2*Fintype.card Ω≤3*(univ.filter (fun a=>Accurate (query q) (g q a))).card)
    (r : Nat) :
    9^r*(univ.filter (fun ω : Fin (2*r) → Ω=>∃q,
      ¬Accurate (query q) (ActualFractionMedian.median (List.ofFn (fun i=>g q (ω i)))))).card≤
        Fintype.card Q*(8^r*Fintype.card Ω^(2*r)) := by
  classical
  let B (q : Q) := univ.filter (fun ω : Fin (2*r) → Ω=>
    ¬Accurate (query q) (ActualFractionMedian.median (List.ofFn (fun i=>g q (ω i)))))
  have he : (univ.filter (fun ω : Fin (2*r) → Ω=>∃q,
      ¬Accurate (query q) (ActualFractionMedian.median (List.ofFn (fun i=>g q (ω i))))))=
      univ.biUnion B := by ext ω; simp [B]
  rw [he]
  calc
    9^r*(univ.biUnion B).card≤9^r*∑q,(B q).card := Nat.mul_le_mul_left _ card_biUnion_le
    _ = ∑q,9^r*(B q).card := by rw [mul_sum]
    _ ≤ ∑_q : Q,8^r*Fintype.card Ω^(2*r) := by
      apply sum_le_sum
      intro q hq
      exact PhysicalMedianAccuracy.median_error_bound (query q) (g q) (hv q) (hgood q) r
    _ = _ := by simp

theorem batch_one_third {Q Ω : Type} [Fintype Q] [Fintype Ω] [DecidableEq Ω]
    (query : Q → SharedPhysicalQuery.Query) (g : Q → Ω → Fraction) (hv : ∀q a,(g q a).2≠0)
    (hgood : ∀q,2*Fintype.card Ω≤3*(univ.filter (fun a=>Accurate (query q) (g q a))).card) :
    let r := 24*(Fintype.card Q+1)
    3*(univ.filter (fun ω : Fin (2*r) → Ω=>∃q,
      ¬Accurate (query q) (ActualFractionMedian.median (List.ofFn (fun i=>g q (ω i)))))).card≤
        Fintype.card Ω^(2*r) := by
  classical
  dsimp only
  let r := 24*(Fintype.card Q+1)
  let B := (univ.filter (fun ω : Fin (2*r) → Ω=>∃q,
    ¬Accurate (query q) (ActualFractionMedian.median (List.ofFn (fun i=>g q (ω i)))))).card
  change 3*B≤Fintype.card Ω^(2*r)
  have he := error_bound query g hv hgood r
  have hb := ActualFractionMedianBatch.amplification_budget (Fintype.card Q)
  have hh : 9^r*(3*B)≤9^r*Fintype.card Ω^(2*r) := by
    calc
      9^r*(3*B)=3*(9^r*B) := by ring
      _ ≤ 3*(Fintype.card Q*(8^r*Fintype.card Ω^(2*r))) := Nat.mul_le_mul_left 3 he
      _ = (3*Fintype.card Q*8^r)*Fintype.card Ω^(2*r) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hb
  exact (mul_le_mul_iff_right₀ (by positivity : 0<(9:Nat)^r)).mp hh

theorem tape_batch_one_third {Q : Type} [Fintype Q]
    (F : SharedPhysicalQuery.Query × List Bool → Fraction) (query : Q → SharedPhysicalQuery.Query)
    (B : Nat)
    (hgood : ∀q,2*2^B≤3*(univ.filter (fun s : Fin B → Bool=>Accurate (query q) (F (query q,List.ofFn s)))).card) :
    let r := 24*(Fintype.card Q+1)
    3*(univ.filter (fun tape : Fin (2*r*B) → Bool=>∃q,
      ¬Accurate (query q) (SeededPhysicalMedian.evaluate F ((r,B,List.ofFn tape),query q)))).card≤
        2^(2*r*B) := by
  classical
  dsimp only
  let r := 24*(Fintype.card Q+1)
  let g (q : Q) (s : Fin B → Bool) := ActualFractionSanitize.sanitize (F (query q,List.ofFn s))
  have hg (q : Q) : 2*Fintype.card (Fin B → Bool)≤3*(univ.filter (fun s=>Accurate (query q) (g q s))).card := by
    have hc : (univ.filter (fun s : Fin B → Bool=>Accurate (query q) (F (query q,List.ofFn s)))).card≤
        (univ.filter (fun s : Fin B → Bool=>Accurate (query q) (g q s))).card := by
      apply card_le_card
      intro s hs
      exact mem_filter.mpr ⟨mem_univ _,PhysicalMedianAccuracy.sanitize_accurate _ _ (mem_filter.mp hs).2⟩
    simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
    exact (hgood q).trans (Nat.mul_le_mul_left 3 hc)
  have hh := batch_one_third query g (fun q s=>ActualFractionSanitize.valid _) hg
  have hc : (univ.filter (fun tape : Fin (2*r*B) → Bool=>∃q,
      ¬Accurate (query q) (SeededPhysicalMedian.evaluate F ((r,B,List.ofFn tape),query q)))).card=
    (univ.filter (fun blocks : Fin (2*r) → (Fin B → Bool)=>∃q,
      ¬Accurate (query q) (ActualFractionMedian.median (List.ofFn (fun i=>g q (blocks i)))))).card := by
    apply Finset.card_equiv BitString.blocksEquiv
    intro tape
    simp only [mem_filter,mem_univ,true_and,SeededMedianTapeSemantics.evaluate_ofFn,BitString.blocksEquiv_apply,g]
  change 3*(univ.filter (fun tape : Fin (2*r*B) → Bool=>∃q,
    ¬Accurate (query q) (SeededPhysicalMedian.evaluate F ((r,B,List.ofFn tape),query q)))).card≤_
  rw [hc]
  simpa only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,←pow_mul,Nat.mul_comm B] using hh

#print axioms tape_batch_one_third
end SourceCountingReduction.PhysicalMedianBatch
