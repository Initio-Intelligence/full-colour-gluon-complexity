import GluonHardness.HamiltonianThreePorts

/-! Replace each point of a full cyclic permutation with a nonempty ordered
block. The successor visits every point of every block exactly once. -/
noncomputable section
namespace HamiltonianBlockExpansion
open Finset Equiv
variable {V : Type*} [Fintype V] [DecidableEq V]
abbrev Block (n : V → ℕ) := (v : V) × Fin (n v)

def first (n : V → ℕ) (hn : ∀ v,0<n v) (v : V) : Block n := ⟨v,0,hn v⟩
def last (n : V → ℕ) (hn : ∀ v,0<n v) (v : V) : Block n := ⟨v,n v-1,by have := hn v; omega⟩
def next (q : Perm V) (n : V → ℕ) (hn : ∀ v,0<n v) (x : Block n) : Block n :=
  if h : x.2.val+1<n x.1 then ⟨x.1,x.2.val+1,h⟩ else first n hn (q x.1)

theorem last_next (q : Perm V) (n : V → ℕ) (hn : ∀ v,0<n v) (v : V) :
    next q n hn (last n hn v)=first n hn (q v) := by
  have := hn v
  simp [next,last,show ¬n v-1+1<n v by omega]

theorem surjective (q : Perm V) (n : V → ℕ) (hn : ∀ v,0<n v) : Function.Surjective (next q n hn) := by
  rintro ⟨v,⟨i,hi⟩⟩
  cases i with
  | zero => exact ⟨last n hn (q.symm v),by rw [last_next,q.apply_symm_apply]; rfl⟩
  | succ i => exact ⟨⟨v,i,by omega⟩,by simp [next,hi]⟩

def lift (q : Perm V) (n : V → ℕ) (hn : ∀ v,0<n v) : Perm (Block n) :=
  Equiv.ofBijective (next q n hn) (surjective q n hn).bijective_of_finite

theorem cyclic (q : Perm V) (hq : q.IsCycleOn (univ : Finset V)) (n : V → ℕ) (hn : ∀ v,0<n v) :
    (lift q n hn).IsCycleOn (univ : Finset (Block n)) := by
  let p := lift q n hn
  have localCycle (v : V) (i : ℕ) (hi : i<n v) : p.SameCycle (first n hn v) ⟨v,i,hi⟩ := by
    induction i with
    | zero => exact Perm.SameCycle.rfl
    | succ i ih =>
      have h := (ih (by omega)).apply_right
      change p.SameCycle _ (next q n hn ⟨v,i,_⟩) at h
      simpa [next,hi] using h
  have advance (v : V) : p.SameCycle (first n hn v) (first n hn (q v)) := by
    have h := (localCycle v (n v-1) (by have := hn v; omega)).apply_right
    change p.SameCycle _ (next q n hn (last n hn v)) at h
    rwa [last_next] at h
  refine ⟨by simp,?_⟩
  rintro ⟨v,i⟩ _ ⟨w,j⟩ _
  obtain ⟨k,_,hk⟩ := hq.exists_pow_eq (mem_univ v) (mem_univ w)
  have path (a : ℕ) : p.SameCycle (first n hn v) (first n hn ((q^a) v)) := by
    induction a with
    | zero => simpa using (Perm.SameCycle.rfl : p.SameCycle (first n hn v) (first n hn v))
    | succ a ih => rw [pow_succ',Perm.mul_apply]; exact ih.trans (advance _)
  have h := path k
  rw [hk] at h
  exact (localCycle v _ i.isLt).symm.trans (h.trans (localCycle w _ j.isLt))

/-- Transport a cyclic ordering, together with its adjacency witnesses, along
a bijective labeling. -/
theorem transport {A B : Type*} [Fintype A] [Fintype B] (e : A ≃ B) (p : Perm A)
    (hp : p.IsCycleOn (univ : Finset A)) (adj : B → B → Prop) (ha : ∀ i,adj (e i) (e (p i))) :
    ∃ t : Perm B,t.IsCycleOn (univ : Finset B) ∧ ∀ j,adj j (t j) := by
  let t := e.permCongr p
  refine ⟨t,⟨by simp,?_⟩,?_⟩
  · intro x _ y _
    obtain ⟨i,rfl⟩ := e.surjective x
    obtain ⟨j,rfl⟩ := e.surjective y
    obtain ⟨k,_,h⟩ := hp.exists_pow_eq (mem_univ i) (mem_univ j)
    refine ⟨(k:ℤ),?_⟩
    rw [zpow_natCast]
    have hv (a : ℕ) : (t^a) (e i)=e ((p^a) i) := by
      induction a with
      | zero => simp
      | succ a ih => rw [pow_succ',Perm.mul_apply,ih,pow_succ',Perm.mul_apply]; simp [t]
    rw [hv,h]
  · intro j; obtain ⟨i,rfl⟩ := e.surjective j; simpa [t] using ha i

end HamiltonianBlockExpansion
