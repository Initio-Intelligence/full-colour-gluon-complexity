import GluonHardness.CurrentInterpolation
import Mathlib.Data.Fintype.EquivFin

/-! Enough small positive integer nodes avoid every root of a bounded-degree denominator. -/
noncomputable section
namespace LegalIntegerNodes
open Polynomial
open scoped BigOperators

theorem bounded_nodes (D : ℂ[X]) (hD : D ≠ 0) (K : ℕ) (hd : D.natDegree ≤ K) :
    ∃ nodes : Fin (K+1) → ℂ, Function.Injective nodes ∧
      ∀ i, D.eval (nodes i) ≠ 0 ∧ ∃ j : ℕ, j < 2*K+1 ∧ nodes i = (j+1 : ℕ) := by
  classical
  let S : Finset ℂ := (Finset.range (2*K+1)).image (fun j : ℕ => ((j+1 : ℕ) : ℂ))
  let B := S.filter (fun z => D.eval z = 0)
  have hBS : B ⊆ S := Finset.filter_subset _ _
  have hB : B.card ≤ K := by
    apply le_trans (card_le_degree_of_subset_roots (p := D) (Z := B) ?_) hd
    intro z hz
    have he : D.eval z = 0 := (Finset.mem_filter.mp (show z ∈ S.filter (fun z => D.eval z = 0) from hz)).2
    exact (mem_roots hD).mpr he
  have hS : S.card = 2*K+1 := by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_range _
    · intro a b hab
      exact Nat.add_right_cancel (Nat.cast_injective hab)
  have hG : K+1 ≤ (S \ B).card := by
    have hc := Finset.card_sdiff_add_card_eq_card hBS
    omega
  obtain ⟨T,hT,hcard⟩ := Finset.exists_subset_card_eq hG
  let e : T ≃ Fin (K+1) := Finset.equivFinOfCardEq hcard
  let nodes : Fin (K+1) → ℂ := fun i => (e.symm i).val
  refine ⟨nodes, ?_, ?_⟩
  · intro i j hij
    apply e.symm.injective
    exact Subtype.ext hij
  · intro i
    have ht := hT (e.symm i).property
    obtain ⟨hs,hb⟩ := Finset.mem_sdiff.mp ht
    refine ⟨?_, ?_⟩
    · intro hz
      exact hb (Finset.mem_filter.mpr ⟨hs,hz⟩)
    · obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hs
      exact ⟨j, Finset.mem_range.mp hj, he.symm⟩

#print axioms bounded_nodes
end LegalIntegerNodes

namespace Color.CurrentInterpolation
open Polynomial CurrentPolynomialEvolution CurrentSelectedDenominator CurrentDenominator
open MetricCurrentEvolution

theorem legal_of_denominator_eval_ne_zero {h : ℕ} (hardZ hardW : Fin h → ℂ)
    (parentZ parentW : ∀ k : ℕ, Fin h ⊕ Fin k) (n : ℕ) (u : ℂ)
    (hn : (commonDenominator hardZ hardW parentZ parentW n).eval u ≠ 0) :
    Legal hardZ hardW parentZ parentW n u := by
  induction n with
  | zero => intro k; exact Fin.elim0 k
  | succ n ih =>
    have hh : ((∀ i, (difference hardZ parentZ n i).eval u ≠ 0) ∧
        (∀ i, (difference hardW parentW n i).eval u ≠ 0)) ∧
        (commonDenominator hardZ hardW parentZ parentW n).eval u ≠ 0 := by
      simpa only [commonDenominator, denominator, eval_mul, eval_prod, mul_ne_zero_iff,
        Finset.prod_ne_zero_iff, Finset.mem_univ, forall_true_left] using hn
    intro k i
    by_cases hk : k.val < n
    · exact ih hh.2 ⟨k.val,hk⟩ i
    · have he : k = Fin.last n := Fin.ext (by simp; omega)
      subst k
      have ht := And.intro (hh.1.1 i) (hh.1.2 i)
      simpa only [difference, eval_sub, emitted, earlier, Fin.val_last] using ht

theorem exists_bounded_legal_nodes {h : ℕ} (hardZ hardW : Fin h → ℂ)
    (parentZ parentW : ∀ k : ℕ, Fin h ⊕ Fin k) (n : ℕ) :
    ∃ nodes : Fin (sampleCount h n) → ℂ, Function.Injective nodes ∧
      (∀ i, Legal hardZ hardW parentZ parentW n (nodes i)) ∧
      ∀ i, ∃ j : ℕ, j < 2*(sampleCount h n-1)+1 ∧ nodes i = (j+1 : ℕ) := by
  let K := 2*(h+n)*n*(n+1)
  obtain ⟨nodes,hi,hn⟩ := LegalIntegerNodes.bounded_nodes
    (commonDenominator hardZ hardW parentZ parentW n)
    (commonDenominator_ne_zero hardZ hardW parentZ parentW n) K
    ((commonDenominator_degree hardZ hardW parentZ parentW n).trans (degreeBudget_polynomial h n))
  refine ⟨nodes,hi,fun i => legal_of_denominator_eval_ne_zero hardZ hardW parentZ parentW n
    (nodes i) (hn i).1, ?_⟩
  intro i
  simpa only [sampleCount, Nat.add_sub_cancel] using (hn i).2

#print axioms legal_of_denominator_eval_ne_zero
#print axioms exists_bounded_legal_nodes
end Color.CurrentInterpolation
