import GluonHardness.EncodedClosedGraphQueries
import GluonHardness.LogarithmicPhysicalMedian

noncomputable section
namespace SourceCountingReduction.GraphMedianAccuracy
open EncodedClosedGraphQueries RationalInterpolationRuntime Finset Cslib
attribute [local instance] Classical.propDecidable
variable (sq : Bool)

theorem sanitize_accurate (q : Query) (y : Fraction) (h : Accurate sq q y) :
    Accurate sq q (ActualFractionSanitize.sanitize y) := by
  intro v e G c he hp hb
  have h' := h G c he hp hb
  rwa [ActualFractionSanitize.unchanged y h'.1]

theorem median_accurate (q : Query) (xs : List Fraction) (hv : ∀ a∈xs,a.2≠0)
    (hg : xs.length<2*(univ.filter (fun i : Fin xs.length => Accurate sq q (xs.get i))).card) :
    Accurate sq q (ActualFractionMedian.median xs) := by
  intro v e G c he hp hb
  refine ⟨ActualFractionMedianSemantics.median_valid xs hv,?_⟩
  apply ActualFractionMedianSemantics.median_accuracy xs hv
  refine hg.trans_le (Nat.mul_le_mul_left 2 (card_le_card ?_))
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _,((mem_filter.mp hi).2 G c he hp hb).2⟩

theorem median_error_bound {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    (q : Query) (g : Ω → Fraction) (hv : ∀a,(g a).2≠0)
    (hgood : 2*Fintype.card Ω≤3*(univ.filter (fun a=>Accurate sq q (g a))).card) (r : Nat) :
    9^r*(univ.filter (fun ω : Fin (2*r) → Ω=>
      ¬Accurate sq q (ActualFractionMedian.median (List.ofFn (fun i=>g (ω i)))))).card≤
      8^r*Fintype.card Ω^(2*r) := by
  let G := univ.filter (fun a=>Accurate sq q (g a))
  have hsub : (univ.filter (fun ω : Fin (2*r) → Ω=>
      ¬Accurate sq q (ActualFractionMedian.median (List.ofFn (fun i=>g (ω i))))))⊆
      univ.filter (fun ω : Fin (2*r) → Ω=>(univ.filter (fun i=>ω i∈G)).card≤r) := by
    intro ω hω
    simp only [mem_filter,mem_univ,true_and] at hω ⊢
    by_contra hn
    apply hω
    apply median_accurate sq q _ (by intro a ha; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha; exact hv (ω i))
    have hc : (univ.filter (fun i : Fin (List.ofFn (fun i : Fin (2*r)=>g (ω i))).length=>
        Accurate sq q ((List.ofFn (fun i : Fin (2*r)=>g (ω i))).get i))).card=
        (univ.filter (fun i : Fin (2*r)=>ω i∈G)).card := by
      apply Finset.card_equiv (finCongr (List.length_ofFn (f:=fun i : Fin (2*r)=>g (ω i))))
      intro i
      simp only [mem_filter,mem_univ,true_and,List.get_eq_getElem,List.getElem_ofFn,G]
      rfl
    rw [hc,List.length_ofFn]
    omega
  exact (Nat.mul_le_mul_left (9^r) (card_le_card hsub)).trans
    (Cslib.card_filter_card_filter_le_le G hgood r)

theorem error_bound {Q Ω : Type} [Fintype Q] [Fintype Ω] [DecidableEq Ω]
    (query : Q → Query) (g : Q → Ω → Fraction) (hv : ∀q a,(g q a).2≠0)
    (hgood : ∀q,2*Fintype.card Ω≤3*(univ.filter (fun a=>Accurate sq (query q) (g q a))).card)
    (r : Nat) :
    9^r*(univ.filter (fun ω : Fin (2*r) → Ω=>∃q,
      ¬Accurate sq (query q) (ActualFractionMedian.median (List.ofFn (fun i=>g q (ω i)))))).card≤
        Fintype.card Q*(8^r*Fintype.card Ω^(2*r)) := by
  classical
  let B (q : Q) := univ.filter (fun ω : Fin (2*r) → Ω=>
    ¬Accurate sq (query q) (ActualFractionMedian.median (List.ofFn (fun i=>g q (ω i)))))
  have he : (univ.filter (fun ω : Fin (2*r) → Ω=>∃q,
      ¬Accurate sq (query q) (ActualFractionMedian.median (List.ofFn (fun i=>g q (ω i))))))=
      univ.biUnion B := by ext ω; simp [B]
  rw [he]
  calc
    9^r*(univ.biUnion B).card≤9^r*∑q,(B q).card := Nat.mul_le_mul_left _ card_biUnion_le
    _ = ∑q,9^r*(B q).card := by rw [mul_sum]
    _ ≤ ∑_q : Q,8^r*Fintype.card Ω^(2*r) := by
      apply sum_le_sum
      intro q hq
      exact median_error_bound sq (query q) (g q) (hv q) (hgood q) r
    _ = _ := by simp

private theorem transfer {q b n : ℕ} (h : 9^(LogarithmicPhysicalMedian.halfRepeats q)*b ≤ q*(8^(LogarithmicPhysicalMedian.halfRepeats q)*n)) :
    3*b≤n := by
  let r := LogarithmicPhysicalMedian.halfRepeats q
  apply (mul_le_mul_iff_right₀ (by positivity : 0<(9 : ℕ)^r)).mp
  calc
    9^r*(3*b)=3*(9^r*b) := by ring
    _ ≤ 3*(q*(8^r*n)) := Nat.mul_le_mul_left 3 h
    _ = (3*q*8^r)*n := by ring
    _ ≤ 9^r*n := Nat.mul_le_mul_right _ (LogarithmicPhysicalMedian.budget q)

theorem batch {Q Ω : Type} [Fintype Q] [Fintype Ω] [DecidableEq Ω]
    (query : Q → Query) (g : Q → Ω → Fraction) (hv : ∀ q s,(g q s).2≠0)
    (hg : ∀ q,2*Fintype.card Ω≤3*(univ.filter (fun s => Accurate sq (query q) (g q s))).card) :
    let r := LogarithmicPhysicalMedian.halfRepeats (Fintype.card Q)
    3*(univ.filter (fun ω : Fin (2*r) → Ω => ∃ q,
      ¬Accurate sq (query q) (ActualFractionMedian.median (List.ofFn (fun i => g q (ω i)))))).card ≤
      Fintype.card Ω^(2*r) :=
  transfer (error_bound sq query g hv hg _)


end SourceCountingReduction.GraphMedianAccuracy
