import GluonHardness.GraphRandomRuntime
import GluonHardness.StandaloneGraphQueryPromise

noncomputable section
namespace SourceCountingReduction.StandaloneRandomGraphHardness
open Turing.MultiTapeTM Cslib Cslib.Logic.PL Cslib.Complexity Finset
open GraphRandomRuntime GraphBatchComposition EncodedClosedGraphQueries RationalInterpolationRuntime
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1200000

def Correct (sq : Bool) (F : Seeded) (p : Polynomial ℕ) : Prop :=
  ∀ q,2*2^(needed p q)≤3*(univ.filter (fun s : Fin (needed p q) → Bool =>
    Accurate sq q (F (q,List.ofFn s)))).card

attribute [local irreducible] Accurate median

theorem exact_success {X : Type} {encX : X ↪ List Bool} (R : Reduction encX encNat)
    (target : X → ℕ) (sq : Bool) (F : Seeded) (p : Polynomial ℕ)
    (hr : ∀ f x,(∀ q∈R.ask x,Accurate sq q (f q)) → R.run f x=target x) (x : X)
    (hF : ∀ q∈R.ask x,2*2^(needed p q)≤3*(univ.filter (fun s : Fin (needed p q) → Bool =>
      Accurate sq q (F (q,List.ofFn s)))).card) :
    2*2^(coins R p x)≤3*(univ.filter (fun s : Fin (coins R p x) → Bool =>
      randomRun R F p (x,List.ofFn s)=target x)).card := by
  classical
  let qs := R.ask x
  let q := fun i : Fin qs.length => qs.get i
  let B := blockSize R p x
  let r := repeats R x
  let g := fun (i : Fin qs.length) (s : Fin B → Bool) => clean F p (q i) (List.ofFn s)
  have hg (i : Fin qs.length) : 2*Fintype.card (Fin B → Bool)≤
      3*(univ.filter (fun s => Accurate sq (q i) (g i s))).card := by
    simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
    have hh := SeededMedianTapeSemantics.padded_good (sufficient R p x (List.get_mem qs i))
      (fun s => Accurate sq (q i) (F (q i,s))) (hF (q i) (List.get_mem qs i))
    refine hh.trans (Nat.mul_le_mul_left 3 (card_le_card ?_))
    intro s hs
    exact mem_filter.mpr ⟨mem_univ _,GraphMedianAccuracy.sanitize_accurate sq _ _ (mem_filter.mp hs).2⟩
  have hh := GraphMedianAccuracy.error_bound sq q g (fun i s => ActualFractionSanitize.valid _) hg r
  simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,←pow_mul,Nat.mul_comm B] at hh
  let bad := fun tape : Fin (2*r*B) → Bool =>
    ∃ i,¬Accurate sq (q i) (median F p ((r,B,List.ofFn tape),q i))
  have eq : (univ.filter bad).card =
      (univ.filter (fun blocks : Fin (2*r) → Fin B → Bool => ∃ i,¬Accurate sq (q i)
        (ActualFractionMedian.median (List.ofFn (fun k => g i (blocks k)))))).card := by
    apply Finset.card_equiv BitString.blocksEquiv
    intro tape
    simp only [mem_filter,mem_univ,true_and,bad,median_ofFn,BitString.blocksEquiv_apply,g]
  have herr : 3*(univ.filter bad).card≤2^(2*r*B) := by
    rw [eq]
    apply (mul_le_mul_iff_right₀ (by positivity : 0<(9:ℕ)^r)).mp
    calc
      _ = 3*(9^r*_) := by ring
      _ ≤ 3*(qs.length*(8^r*2^(2*r*B))) := Nat.mul_le_mul_left 3 hh
      _ = (3*qs.length*8^r)*2^(2*r*B) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (LogarithmicPhysicalMedian.budget qs.length)
  let good := fun tape : Fin (2*r*B) → Bool => randomRun R F p (x,List.ofFn tape)=target x
  have hsub : univ.filter (fun s => ¬good s)⊆univ.filter bad := by
    intro s hs
    apply mem_filter.mpr; refine ⟨mem_univ _,?_⟩
    by_contra h
    apply (mem_filter.mp hs).2
    apply hr
    intro a ha
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp (show a∈qs from ha)
    subst a
    exact not_not.mp (show ¬¬Accurate sq (q i) (median F p ((r,B,List.ofFn s),q i)) from fun hn => h ⟨i,hn⟩)
  have hbad := card_le_card hsub
  have hsum := card_filter_add_card_filter_not (s:=(univ : Finset (Fin (2*r*B) → Bool))) good
  simp only [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] at hsum
  change 2*2^(2*r*B)≤3*(univ.filter good).card
  omega

theorem sharpSAT (sq : Bool) (F : Seeded) (p : Polynomial ℕ) (hF : Correct sq F p)
    (ht : ComputableInPolyTime F seededEnc fractionEncoding) : SharpSAT∈ExactCountingClasses.FBPP encCNF :=
  ExactCountingClasses.mem_FBPP_of_variable_budget _ _ _ _
    (coins_time (StandaloneGraphHardness.reduction sq) p)
    (random_time (StandaloneGraphHardness.reduction sq) F p ht)
    (fun φ => exact_success _ SharpSAT sq F p (StandaloneGraphHardness.correct sq) φ (fun q _ => hF q))

theorem sharpP_subset_FBPP (sq : Bool) (F : Seeded) (p : Polynomial ℕ) (hF : Correct sq F p)
    (ht : ComputableInPolyTime F seededEnc fractionEncoding) {X : Type} (enc : X ↪ List Bool) :
    SharpP enc⊆ExactCountingClasses.FBPP enc :=
  ExactCountingClasses.SharpP_subset_FBPP_of_SharpSAT (sharpSAT sq F p hF ht) enc

theorem promised (sq : Bool) (F : Seeded) (p : Polynomial ℕ)
    (hF : ∀ q,StandaloneGraphQueryPromise.Legal sq q →
      2*2^(needed p q)≤3*(univ.filter (fun s : Fin (needed p q) → Bool =>
        Accurate sq q (F (q,List.ofFn s)))).card)
    (ht : ComputableInPolyTime F seededEnc fractionEncoding) {X : Type} (enc : X ↪ List Bool) :
    SharpP enc⊆ExactCountingClasses.FBPP enc := by
  apply ExactCountingClasses.SharpP_subset_FBPP_of_SharpSAT _ enc
  exact ExactCountingClasses.mem_FBPP_of_variable_budget _ _ _ _
    (coins_time (StandaloneGraphHardness.reduction sq) p)
    (random_time (StandaloneGraphHardness.reduction sq) F p ht)
    (fun φ => exact_success _ SharpSAT sq F p (StandaloneGraphHardness.correct sq) φ
      (fun q hq => hF q (StandaloneGraphQueryPromise.all_queries sq φ q hq)))

end SourceCountingReduction.StandaloneRandomGraphHardness
