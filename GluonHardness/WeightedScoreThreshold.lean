import Mathlib.Algebra.Order.Field.Power
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Exact rational partition evaluation decides an integer-score threshold
when the base exceeds the number of configurations. -/
namespace WeightedScoreThreshold
open scoped BigOperators

theorem partition_threshold {α : Type*} [Fintype α] (score : α → Int)
    (K : Int) (x : Rat) (hx : 1<x) (hcard : (Fintype.card α : Rat)<x) :
    x^K≤∑ a : α,x^(score a) ↔ ∃ a, K≤score a := by
  classical
  have hx0 : 0<x := lt_trans (by norm_num) hx
  have hxne : x≠0 := ne_of_gt hx0
  constructor
  · intro h
    by_contra hn
    push Not at hn
    have hs : (∑ a : α,x^(score a))≤(Fintype.card α : Rat)*x^(K-1) := by
      calc
        _ ≤ ∑ a : α,x^(K-1) := by
          apply Finset.sum_le_sum
          intro a _
          exact zpow_le_zpow_right₀ hx.le (by have := hn a; omega)
        _ = _ := by simp
    have ht : (Fintype.card α : Rat)*x^(K-1)<x^K := by
      calc
        _ < x*x^(K-1) := mul_lt_mul_of_pos_right hcard (zpow_pos hx0 _)
        _ = x^K := by
          nth_rw 1 [← zpow_one x]
          rw [← zpow_add₀ hxne]
          congr 1
          omega
    exact (not_lt_of_ge h) (hs.trans_lt ht)
  · rintro ⟨a,ha⟩
    exact (zpow_le_zpow_right₀ hx.le ha).trans
      (Finset.single_le_sum (fun b _ => (zpow_pos hx0 (score b)).le) (Finset.mem_univ a))

#print axioms partition_threshold
end WeightedScoreThreshold
