import GluonHardness.ActualFractionMedianSemantics
import Complexity.Foundations.Combinatorics.MajorityVote

/-! Amplification for the actual executable rational-median program. This does
not yet construct the random tape or compose the physical-query union bound. -/
namespace SourceCountingReduction.ActualFractionMedianAmplification
open RationalInterpolationRuntime ActualFractionMedian ActualFractionMedianSemantics Finset Cslib

theorem error_bound {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    (g : Ω → Fraction) (hv : ∀a,(g a).2≠0) (μ t : Real)
    (hgood : 2*Fintype.card Ω≤3*(univ.filter (fun a => |(value (g a) : Real)-μ|≤t)).card)
    (r : Nat) :
    9^r * (univ.filter (fun ω : Fin (2*r) → Ω =>
      t < |(value (ActualFractionMedian.median (List.ofFn (fun i => g (ω i)))) : Real)-μ|)).card ≤
      8^r * Fintype.card Ω^(2*r) := by
  classical
  let G := univ.filter (fun a => |(value (g a) : Real)-μ|≤t)
  have hsub : (univ.filter (fun ω : Fin (2*r) → Ω =>
      t < |(value (ActualFractionMedian.median (List.ofFn (fun i => g (ω i)))) : Real)-μ|)) ⊆
      (univ.filter (fun ω : Fin (2*r) → Ω => (univ.filter (fun i => ω i∈G)).card≤r)) := by
    intro ω hω
    simp only [mem_filter,mem_univ,true_and] at hω ⊢
    by_contra hh
    have hg : (List.ofFn (fun i => g (ω i))).length <
        2*(univ.filter (fun i : Fin (List.ofFn (fun i => g (ω i))).length =>
          |(value ((List.ofFn (fun i => g (ω i))).get i) : Real)-μ|≤t)).card := by
      simp only [G,mem_filter,mem_univ,true_and] at hh
      have hc : (univ.filter (fun i : Fin (List.ofFn (fun i => g (ω i))).length =>
          |(value ((List.ofFn (fun i => g (ω i))).get i) : Real)-μ|≤t)).card =
          (univ.filter (fun i : Fin (2*r) => |(value (g (ω i)) : Real)-μ|≤t)).card := by
        apply Finset.card_equiv (finCongr (List.length_ofFn (f := fun i => g (ω i))))
        intro i
        simp only [Finset.mem_filter,Finset.mem_univ,true_and,List.get_eq_getElem,List.getElem_ofFn]
        rfl
      rw [hc,List.length_ofFn]
      omega
    have hhvalid : ∀a∈List.ofFn (fun i => g (ω i)),a.2≠0 := by
      intro a ha
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
      exact hv (ω i)
    exact (not_lt_of_ge (median_accuracy _ hhvalid μ t hg)) hω
  exact (Nat.mul_le_mul_left (9^r) (card_le_card hsub)).trans
    (card_filter_card_filter_le_le G hgood r)

#print axioms error_bound
end SourceCountingReduction.ActualFractionMedianAmplification
