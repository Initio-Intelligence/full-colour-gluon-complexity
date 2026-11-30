import GluonHardness.PhysicalAccuracyExtension
import GluonHardness.ActualFractionMedianSemantics
import GluonHardness.ActualFractionSanitize
import Complexity.Foundations.Combinatorics.MajorityVote

/-! Majority accuracy of the actual rational median for the physical evaluator
contract, including basis independence and queries outside the physical domain. -/
noncomputable section
namespace SourceCountingReduction.PhysicalMedianAccuracy
open RationalInterpolationRuntime PhysicalAccuracyExtension Finset
open Color Color.FourGluonSeed Color.EncodedPhysicalQuerySemantics Color.RealSliceFiniteQuery
attribute [local instance] Classical.propDecidable

theorem accurate_any_basis (q : SharedPhysicalQuery.Query) (a : Fraction) (ha : Accurate q a)
    (n : Nat) (hlen : q.1.2.length=4+n) (hden : 0<q.1.1)
    (E : Fin (4+n) → Fin 2 → R4) (hE : Admissible (decodedMomenta q n) E) :
    a.2≠0 ∧ |(value a : Real)-TreeInclusiveObservable.squaredNorm (decodedMomenta q n) E 0|≤
      (1/2 : Real)^q.2*TreeInclusiveObservable.squaredNorm (decodedMomenta q n) E 0 := by
  obtain ⟨hv,F,hF,he⟩ := ha n hlen hden ⟨E,hE⟩
  have hn := TreeInclusiveBasis.squaredNorm_basis_independent (decodedMomenta q n) F E 0
    hE.conservation hE.null hE.nonzero (fun i=>hE.channels.internal i) hF.basis hE.basis
  exact ⟨hv,by simpa only [hn] using he⟩

theorem sanitize_accurate (q : SharedPhysicalQuery.Query) (a : Fraction) (ha : Accurate q a) :
    Accurate q (ActualFractionSanitize.sanitize a) := by
  intro n hl hd he
  have hh := ha n hl hd he
  rw [ActualFractionSanitize.unchanged a hh.1]
  exact hh

theorem median_accurate (q : SharedPhysicalQuery.Query) (xs : List Fraction)
    (hv : ∀a∈xs,a.2≠0)
    (hg : xs.length<2*(univ.filter (fun i : Fin xs.length=>Accurate q (xs.get i))).card) :
    Accurate q (ActualFractionMedian.median xs) := by
  intro n hl hd he
  obtain ⟨E,hE⟩ := he
  refine ⟨ActualFractionMedianSemantics.median_valid xs hv,E,hE,?_⟩
  apply ActualFractionMedianSemantics.median_accuracy xs hv
  have hc : (univ.filter (fun i : Fin xs.length=>Accurate q (xs.get i))).card≤
      (univ.filter (fun i : Fin xs.length=>
        |(value (xs.get i) : Real)-TreeInclusiveObservable.squaredNorm (decodedMomenta q n) E 0|≤
          (1/2 : Real)^q.2*TreeInclusiveObservable.squaredNorm (decodedMomenta q n) E 0)).card := by
    apply card_le_card
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,(accurate_any_basis q _ (mem_filter.mp hi).2 n hl hd E hE).2⟩
  omega

theorem median_error_bound {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    (q : SharedPhysicalQuery.Query) (g : Ω → Fraction) (hv : ∀a,(g a).2≠0)
    (hgood : 2*Fintype.card Ω≤3*(univ.filter (fun a=>Accurate q (g a))).card) (r : Nat) :
    9^r*(univ.filter (fun ω : Fin (2*r) → Ω=>
      ¬Accurate q (ActualFractionMedian.median (List.ofFn (fun i=>g (ω i)))))).card≤
      8^r*Fintype.card Ω^(2*r) := by
  let G := univ.filter (fun a=>Accurate q (g a))
  have hsub : (univ.filter (fun ω : Fin (2*r) → Ω=>
      ¬Accurate q (ActualFractionMedian.median (List.ofFn (fun i=>g (ω i))))))⊆
      univ.filter (fun ω : Fin (2*r) → Ω=>(univ.filter (fun i=>ω i∈G)).card≤r) := by
    intro ω hω
    simp only [mem_filter,mem_univ,true_and] at hω ⊢
    by_contra hn
    apply hω
    apply median_accurate q _ (by intro a ha; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha; exact hv (ω i))
    have hc : (univ.filter (fun i : Fin (List.ofFn (fun i : Fin (2*r)=>g (ω i))).length=>
        Accurate q ((List.ofFn (fun i : Fin (2*r)=>g (ω i))).get i))).card=
        (univ.filter (fun i : Fin (2*r)=>ω i∈G)).card := by
      apply Finset.card_equiv (finCongr (List.length_ofFn (f:=fun i : Fin (2*r)=>g (ω i))))
      intro i
      simp only [mem_filter,mem_univ,true_and,List.get_eq_getElem,List.getElem_ofFn,G]
      rfl
    rw [hc,List.length_ofFn]
    omega
  exact (Nat.mul_le_mul_left (9^r) (card_le_card hsub)).trans
    (Cslib.card_filter_card_filter_le_le G hgood r)

#print axioms median_accurate
#print axioms median_error_bound
end SourceCountingReduction.PhysicalMedianAccuracy
