import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.SplitIfs
import GluonHardness.CoalitionEdgeExtension

/-! Degree-three wheel vertex gadget for the classical planar independent-set
route. This is a local score certificate, not a global planar reduction. -/
namespace CoalitionLocalGadget
open scoped BigOperators

def ringNext (i : Fin 6) : Fin 6 := ⟨(i.val+1)%6,Nat.mod_lt _ (by decide)⟩
def boolBase (b : Fin 6 → Bool) : Int :=
  (∑ i, if b i then 1 else 0)-3*(∑ i,if b i && b (ringNext i) then 1 else 0)
def alternating (b : Fin 6 → Bool) : Prop :=
  (b=![true,false,true,false,true,false]) ∨ (b=![false,true,false,true,false,true])

theorem bool_certificate : ∀ b : Fin 6 → Bool,
    boolBase b≤3 ∧ (boolBase b=3 → alternating b) := by
  unfold alternating
  decide +kernel

def eqWeight {α : Type*} [DecidableEq α] (a b : α) : Int := if a=b then 1 else 0

def ringLabel (i : Fin 6) : Fin 7 := ⟨i.val+1,by omega⟩
def vertexBase {α : Type*} [DecidableEq α] (c : Fin 7 → α) : Int :=
  (∑ i : Fin 6,eqWeight (c 0) (c (ringLabel i)))-
    3*(∑ i : Fin 6,eqWeight (c (ringLabel i)) (c (ringLabel (ringNext i))))
def selectedBits {α : Type*} [DecidableEq α] (c : Fin 7 → α) : Fin 6 → Bool :=
  fun i => decide (c 0=c (ringLabel i))

theorem vertexBase_le_boolBase {α : Type*} [DecidableEq α] (c : Fin 7 → α) :
    vertexBase c≤boolBase (selectedBits c) := by
  have hn : (∑ i : Fin 6,if selectedBits c i && selectedBits c (ringNext i) then (1 : Int) else 0)≤
      ∑ i : Fin 6,eqWeight (c (ringLabel i)) (c (ringLabel (ringNext i))) := by
    apply Finset.sum_le_sum
    intro i _
    by_cases h₁ : c 0=c (ringLabel i)
    · by_cases h₂ : c 0=c (ringLabel (ringNext i))
      · simp [selectedBits,h₁,h₂,eqWeight,h₁.symm.trans h₂]
      · simp [selectedBits,h₁,h₂,eqWeight]
    · simp only [selectedBits,h₁,decide_false,Bool.false_and,Bool.false_eq_true,ite_false]
      unfold eqWeight
      split_ifs <;> omega
  have hp : (∑ i : Fin 6,eqWeight (c 0) (c (ringLabel i)))=
      ∑ i : Fin 6,if selectedBits c i then (1 : Int) else 0 := by
    simp [selectedBits,eqWeight]
  unfold vertexBase boolBase
  rw [hp]
  omega

theorem vertexBase_bound {α : Type*} [DecidableEq α] (c : Fin 7 → α) : vertexBase c≤3 :=
  (vertexBase_le_boolBase c).trans (bool_certificate (selectedBits c)).1

theorem vertexBase_max_alternates {α : Type*} [DecidableEq α] (c : Fin 7 → α)
    (h : vertexBase c=3) : alternating (selectedBits c) := by
  apply (bool_certificate (selectedBits c)).2
  have h₁ := vertexBase_le_boolBase c
  have h₂ := (bool_certificate (selectedBits c)).1
  omega

def vertexScore {α : Type*} [DecidableEq α] (c : Fin 7 → α) (C : Int) : Int :=
  C*vertexBase c+eqWeight (c 0) (c 1)

theorem vertexScore_bound {α : Type*} [DecidableEq α] (c : Fin 7 → α)
    (C : Int) (hC : 0≤C) : vertexScore c C≤3*C+1 := by
  have hb := mul_le_mul_of_nonneg_left (vertexBase_bound c) hC
  have hs : eqWeight (c 0) (c 1)≤1 := by unfold eqWeight; split_ifs <;> omega
  unfold vertexScore
  nlinarith

theorem vertexScore_near_max {α : Type*} [DecidableEq α] (c : Fin 7 → α)
    (C : Int) (hC : 0<C) (h : 2*C+1<vertexScore c C) : alternating (selectedBits c) := by
  apply vertexBase_max_alternates c
  have hb := vertexBase_bound c
  have hs : eqWeight (c 0) (c 1)≤1 := by unfold eqWeight; split_ifs <;> omega
  by_contra he
  have hbase : vertexBase c≤2 := by omega
  have hm := mul_le_mul_of_nonneg_left hbase (le_of_lt hC)
  unfold vertexScore at h
  nlinarith

#print axioms bool_certificate
#print axioms vertexBase_bound
#print axioms vertexBase_max_alternates
#print axioms vertexScore_bound
#print axioms vertexScore_near_max
end CoalitionLocalGadget
