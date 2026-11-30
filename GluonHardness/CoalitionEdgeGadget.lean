import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Ring.Int
import GluonHardness.CoalitionGadgetGeneral

/-! Literal three-piece beta-alpha-beta chain. No planar global compiler is
asserted by this local obstruction lemma. -/
namespace CoalitionLocalGadget

def edgeScore {α : Type*} [DecidableEq α] (c : Fin 14 → α) : ℤ :=
  beta ![c 0,c 1,c 8,c 9,c 2,c 3]+
  alpha ![c 2,c 3,c 10,c 11,c 4,c 5]+
  beta ![c 4,c 5,c 12,c 13,c 6,c 7]

theorem edge_bound {α : Type*} [DecidableEq α] (c : Fin 14 → α) :
    edgeScore c ≤ 16 := by
  have h₁ := (certificate ![c 0,c 1,c 8,c 9,c 2,c 3]).2.1
  have h₂ := (certificate ![c 2,c 3,c 10,c 11,c 4,c 5]).1
  have h₃ := (certificate ![c 4,c 5,c 12,c 13,c 6,c 7]).2.1
  unfold edgeScore
  omega

theorem edge_obstruction {α : Type*} [DecidableEq α] (c : Fin 14 → α)
    (h : edgeScore c=16) : ¬(c 0=c 1 ∧ c 6=c 7) := by
  have h₁ := certificate ![c 0,c 1,c 8,c 9,c 2,c 3]
  have h₂ := certificate ![c 2,c 3,c 10,c 11,c 4,c 5]
  have h₃ := certificate ![c 4,c 5,c 12,c 13,c 6,c 7]
  have e₁ : beta ![c 0,c 1,c 8,c 9,c 2,c 3]=5 := by unfold edgeScore at h; omega
  have e₂ : alpha ![c 2,c 3,c 10,c 11,c 4,c 5]=6 := by unfold edgeScore at h; omega
  have e₃ : beta ![c 4,c 5,c 12,c 13,c 6,c 7]=5 := by unfold edgeScore at h; omega
  have r₁ := (h₁.2.2.2 e₁).2.2
  have r₂ := (h₂.2.2.1 e₂).2.2
  have r₃ := (h₃.2.2.2 e₃).2.2
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one] at r₁ r₂ r₃
  tauto

theorem edge_near_max {α : Type*} [DecidableEq α] (c : Fin 14 → α)
    (C : ℤ) (hC : 0<C) (h : 15*C<C*edgeScore c) : ¬(c 0=c 1 ∧ c 6=c 7) := by
  apply edge_obstruction c
  have hb := edge_bound c
  by_contra he
  have hs : edgeScore c≤15 := by omega
  have hm := mul_le_mul_of_nonneg_left hs (le_of_lt hC)
  nlinarith

#print axioms edge_bound
#print axioms edge_obstruction
#print axioms edge_near_max
end CoalitionLocalGadget
