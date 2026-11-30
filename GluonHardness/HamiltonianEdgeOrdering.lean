import GluonHardness.HamiltonianBlockExpansion
import Mathlib.Data.Sym.Sym2

/-! Extend a spanning vertex cycle to a cyclic ordering of all edges.
The outgoing cycle edge is last in each vertex block. -/
noncomputable section
namespace HamiltonianEdgeOrdering
open Equiv Finset HamiltonianBlockExpansion
variable {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]

theorem arc_injective (q : Perm V) (hq : q.IsCycleOn (univ : Finset V)) (hc : 3≤Fintype.card V) :
    Function.Injective (fun i => s(i,q i)) := by
  intro i j h
  rcases Sym2.eq_iff.mp h with ⟨h,_⟩|⟨a,b⟩
  · exact h
  · have hr : (q^2) i=i := by simp [pow_two,Perm.mul_apply,b,a.symm]
    have hd := (hq.pow_apply_eq (mem_univ i)).mp hr
    rw [card_univ] at hd
    have := Nat.le_of_dvd (by decide : 0<2) hd
    omega

theorem order (ends : I → Sym2 V) (q : Perm V) (hq : q.IsCycleOn (univ : Finset V))
    (hc : 3≤Fintype.card V) (hex : ∀ v,∃ i,ends i=s(v,q v)) :
    ∃ p : Perm I,p.IsCycleOn (univ : Finset I) ∧ ∀ i,∃ v,v∈ends i ∧ v∈ends (p i) := by
  classical
  choose arc harc using hex
  have hinj : Function.Injective arc := fun v w he => arc_injective q hq hc
    ((harc v).symm.trans ((congrArg ends he).trans (harc w)))
  have point (e : Sym2 V) : ∃ v,v∈e := Sym2.ind (fun a b => ⟨a,by simp⟩) e
  let owner := fun i => if h : ∃ v,arc v=i then h.choose else (point (ends i)).choose
  have at_arc (v : V) : owner (arc v)=v := by
    have h : ∃ w,arc w=arc v := ⟨v,rfl⟩
    simp only [owner,dif_pos h]
    exact hinj h.choose_spec
  have at_end (i : I) : owner i∈ends i := by
    by_cases h : ∃ v,arc v=i
    · obtain ⟨v,rfl⟩ := h; rw [at_arc,harc]; simp
    · simp only [owner,dif_neg h]; exact (point (ends i)).choose_spec
  let Fib := fun v => {i // owner i=v}
  let n := fun v => Fintype.card (Fib v)
  let distinguished := fun v => (⟨arc v,at_arc v⟩ : Fib v)
  have hn (v : V) : 0<n v := Fintype.card_pos_iff.mpr ⟨distinguished v⟩
  let f := fun v => (Fintype.equivFin (Fib v)).symm
  let perm := fun v => Equiv.swap (f v (last n hn v).2) (distinguished v)
  let index := fun v => (f v).trans (perm v)
  let E := (Equiv.sigmaCongrRight index).trans (Equiv.sigmaFiberEquiv owner)
  have own (v : V) (k : Fin (n v)) : owner (E ⟨v,k⟩)=v := (index v k).property
  have belongs (v : V) (k : Fin (n v)) : v∈ends (E ⟨v,k⟩) := by
    have h := at_end (E ⟨v,k⟩); rw [own] at h; exact h
  have finalEdge (v : V) : E (last n hn v)=arc v := by
    change ((perm v) (f v (last n hn v).2)).val=arc v
    simp [perm,distinguished]
  apply transport E (lift q n hn) (cyclic q hq n hn)
    (fun i j => ∃ v,v∈ends i ∧ v∈ends j)
  intro x
  obtain ⟨v,k⟩ := x
  change ∃ w,w∈ends (E ⟨v,k⟩) ∧ w∈ends (E (next q n hn ⟨v,k⟩))
  by_cases h : k.val+1<n v
  · rw [next,dif_pos h]
    exact ⟨v,belongs v k,belongs v ⟨_,h⟩⟩
  · have hk : (⟨v,k⟩ : Block n)=last n hn v := by
      have eq : k=⟨n v-1,by have := hn v; omega⟩ := Fin.ext (by have hi : k.val<n v := k.isLt; change k.val=n v-1; dsimp only [n] at hi h ⊢; omega)
      exact congrArg (Sigma.mk v) eq
    rw [hk,last_next,finalEdge,harc]
    refine ⟨q v,by simp,?_⟩
    exact belongs (q v) (first n hn (q v)).2

end HamiltonianEdgeOrdering
