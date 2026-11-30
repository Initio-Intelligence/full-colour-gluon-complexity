import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Tactic

/-! Contraction of a cyclic traversal through vertex gadgets with at most
three ports. Every visited gadget has exactly one entry and one exit. -/
noncomputable section
namespace HamiltonianThreePorts
open Equiv Finset
variable {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
variable (p : Perm I) (owner : I → V)

def outs (v : V) := univ.filter fun i => owner i=v ∧ owner (p i)≠v
def ins (v : V) := univ.filter fun i => owner i≠v ∧ owner (p i)=v
def boundary (v : V) := outs p owner v ∪ ins p owner v

theorem balanced (v : V) : (outs p owner v).card=(ins p owner v).card := by
  let stay := univ.filter fun i => owner i=v ∧ owner (p i)=v
  have s₁ : outs p owner v ∪ stay=univ.filter (fun i => owner i=v) := by
    ext i; simp [outs,stay]; tauto
  have s₂ : ins p owner v ∪ stay=univ.filter (fun i => owner (p i)=v) := by
    ext i; simp [ins,stay]; tauto
  have d₁ : Disjoint (outs p owner v) stay := by
    rw [disjoint_left]; intro i hi h; exact (mem_filter.mp hi).2.2 (mem_filter.mp h).2.2
  have d₂ : Disjoint (ins p owner v) stay := by
    rw [disjoint_left]; intro i hi h; exact (mem_filter.mp hi).2.1 (mem_filter.mp h).2.1
  have eq : (univ.filter (fun i => owner i=v)).card=(univ.filter (fun i => owner (p i)=v)).card := by
    apply Finset.card_equiv p.symm
    intro i; simp
  rw [←s₁,←s₂,card_union_of_disjoint d₁,card_union_of_disjoint d₂] at eq
  omega

theorem boundary_even (v : V) : (boundary p owner v).card=2*(outs p owner v).card := by
  have dis : Disjoint (outs p owner v) (ins p owner v) := by
    rw [disjoint_left]; intro i hi h; exact (mem_filter.mp h).2.1 (mem_filter.mp hi).2.1
  rw [boundary,card_union_of_disjoint dis,←balanced]; omega

theorem leaves [Nontrivial V] (hp : p.IsCycleOn (univ : Finset I)) (hs : Function.Surjective owner)
    (v : V) : (outs p owner v).Nonempty := by
  by_contra h
  have closed (i : I) (hi : owner i=v) : owner (p i)=v := by
    by_contra hn; exact h ⟨i,mem_filter.mpr ⟨mem_univ _,hi,hn⟩⟩
  obtain ⟨w,hw⟩ := exists_ne v
  obtain ⟨i,hi⟩ := hs v
  obtain ⟨j,hj⟩ := hs w
  have all (k : ℕ) : owner ((p^k) i)=v := by
    induction k with
    | zero => simpa using hi
    | succ k ih => rw [pow_succ',Perm.mul_apply]; exact closed _ ih
  obtain ⟨k,_,hij⟩ := hp.exists_pow_eq (mem_univ i) (mem_univ j)
  exact hw (hj ▸ hij ▸ all k)

theorem one_port [Nontrivial V] (hp : p.IsCycleOn (univ : Finset I)) (hs : Function.Surjective owner)
    (v : V) (hb : (boundary p owner v).card≤3) :
    (outs p owner v).card=1 ∧ (ins p owner v).card=1 := by
  have := card_pos.mpr (leaves p owner hp hs v)
  rw [boundary_even] at hb; rw [←balanced]; omega

theorem contract [Nontrivial V] (hp : p.IsCycleOn (univ : Finset I)) (hs : Function.Surjective owner)
    (hb : ∀ v,(boundary p owner v).card≤3) :
    ∃ q : Perm V,q.IsCycleOn (univ : Finset V) ∧
      ∀ v,∃ i,owner i=v ∧ owner (p i)=q v ∧ q v≠v := by
  classical
  have ho v := (card_eq_one.mp (one_port p owner hp hs v (hb v)).1)
  have hi v := (card_eq_one.mp (one_port p owner hp hs v (hb v)).2)
  choose out hout using ho
  choose inn hinn using hi
  have outspec (v : V) : owner (out v)=v ∧ owner (p (out v))≠v := by
    have h : out v∈outs p owner v := by rw [hout]; simp
    exact (mem_filter.mp h).2
  let next := fun v => owner (p (out v))
  have edge (i : I) (hd : owner i≠owner (p i)) : next (owner i)=owner (p i) := by
    have h : i∈outs p owner (owner i) := mem_filter.mpr ⟨mem_univ _,rfl,hd.symm⟩
    rw [hout,mem_singleton] at h
    exact congrArg (fun k => owner (p k)) h.symm
  have inj : Function.Injective next := by
    intro v w h
    have inc (a : V) : out a∈ins p owner (next a) :=
      mem_filter.mpr ⟨mem_univ _,by rw [(outspec a).1]; exact (outspec a).2.symm,rfl⟩
    have hv := inc v; have hw := inc w
    rw [h,hinn,mem_singleton] at hv
    rw [hinn,mem_singleton] at hw
    exact (outspec v).1.symm.trans ((congrArg owner (hv.trans hw.symm)).trans (outspec w).1)
  let q : Perm V := Equiv.ofBijective next ⟨inj,Finite.surjective_of_injective inj⟩
  refine ⟨q,⟨by simp,?_⟩,fun v => ⟨out v,(outspec v).1,rfl,(outspec v).2⟩⟩
  intro v _ w _
  obtain ⟨i,rfl⟩ := hs v
  obtain ⟨j,rfl⟩ := hs w
  have hop (i : I) : q.SameCycle (owner i) (owner (p i)) := by
    by_cases h : owner i=owner (p i)
    · rw [h]
    · rw [←edge i h]; exact Perm.SameCycle.rfl.apply_right
  obtain ⟨k,_,hij⟩ := hp.exists_pow_eq (mem_univ i) (mem_univ j)
  have all (n : ℕ) : q.SameCycle (owner i) (owner ((p^n) i)) := by
    induction n with
    | zero => simpa using (Perm.SameCycle.rfl : q.SameCycle (owner i) (owner i))
    | succ n ih => rw [pow_succ',Perm.mul_apply]; exact ih.trans (hop _)
  exact hij ▸ all k

end HamiltonianThreePorts
