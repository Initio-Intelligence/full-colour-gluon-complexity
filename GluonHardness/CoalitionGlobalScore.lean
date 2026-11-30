import GluonHardness.CoalitionVertexGadget

/-! Global score separation for the degree-three gadget family. Wiring,
planarity, and the encoded source compiler are not assumed proved here. -/
namespace CoalitionLocalGadget
open scoped BigOperators

def globalBase {α : Type*} [DecidableEq α] {N M : Nat}
    (v : Fin N → Fin 7 → α) (e : Fin M → Fin 14 → α) : Int :=
  (∑ i,vertexBase (v i))+(∑ j,edgeScore (e j))
def globalBonus {α : Type*} [DecidableEq α] {N : Nat}
    (v : Fin N → Fin 7 → α) : Int := ∑ i,eqWeight (v i 0) (v i 1)
def globalScore {α : Type*} [DecidableEq α] {N M : Nat}
    (v : Fin N → Fin 7 → α) (e : Fin M → Fin 14 → α) (C : Int) : Int :=
  C*globalBase v e+globalBonus v

theorem globalBonus_bound {α : Type*} [DecidableEq α] {N : Nat}
    (v : Fin N → Fin 7 → α) : globalBonus v≤N := by
  calc
    globalBonus v ≤ ∑ i : Fin N,(1 : Int) := by
      apply Finset.sum_le_sum
      intro i _
      unfold eqWeight
      split_ifs <;> omega
    _ = N := by simp

theorem globalBase_bound {α : Type*} [DecidableEq α] {N M : Nat}
    (v : Fin N → Fin 7 → α) (e : Fin M → Fin 14 → α) :
    globalBase v e≤3*(N : Int)+16*(M : Int) := by
  have hv := Finset.sum_le_sum (s := Finset.univ) (fun i _ => vertexBase_bound (v i))
  have he := Finset.sum_le_sum (s := Finset.univ) (fun j _ => edge_bound (e j))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hv he
  unfold globalBase
  linarith

theorem global_high_base {α : Type*} [DecidableEq α] {N M : Nat}
    (v : Fin N → Fin 7 → α) (e : Fin M → Fin 14 → α)
    (C : Int) (hC : 0<C)
    (h : C*(3*(N : Int)+16*(M : Int)-1)+N<globalScore v e C) :
    globalBase v e=3*(N : Int)+16*(M : Int) := by
  have hb := globalBase_bound v e
  have hbonus := globalBonus_bound v
  by_contra hn
  have hm : globalBase v e≤3*(N : Int)+16*(M : Int)-1 := by omega
  have hp := mul_le_mul_of_nonneg_left hm (le_of_lt hC)
  unfold globalScore at h
  linarith

theorem global_max_local {α : Type*} [DecidableEq α] {N M : Nat}
    (v : Fin N → Fin 7 → α) (e : Fin M → Fin 14 → α)
    (h : globalBase v e=3*(N : Int)+16*(M : Int)) :
    (∀ i,vertexBase (v i)=3) ∧ (∀ j,edgeScore (e j)=16) := by
  have hv : ∀ i : Fin N,0≤3-vertexBase (v i) := fun i => sub_nonneg.mpr (vertexBase_bound (v i))
  have he : ∀ j : Fin M,0≤16-edgeScore (e j) := fun j => sub_nonneg.mpr (edge_bound (e j))
  have hz : (∑ i : Fin N,(3-vertexBase (v i)))+(∑ j : Fin M,(16-edgeScore (e j)))=0 := by
    simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    unfold globalBase at h
    linarith
  have hvsum := Finset.sum_nonneg (s := Finset.univ) (fun i _ => hv i)
  have hesum := Finset.sum_nonneg (s := Finset.univ) (fun j _ => he j)
  constructor
  · intro i
    have hi := Finset.single_le_sum (fun j (_ : j∈(Finset.univ : Finset (Fin N))) => hv j) (Finset.mem_univ i)
    linarith [hv i]
  · intro j
    have hj := Finset.single_le_sum (fun i (_ : i∈(Finset.univ : Finset (Fin M))) => he i) (Finset.mem_univ j)
    linarith [he j]

#print axioms global_high_base
#print axioms global_max_local
end CoalitionLocalGadget
