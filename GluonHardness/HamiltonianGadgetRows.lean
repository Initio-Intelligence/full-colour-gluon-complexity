import GluonHardness.HamiltonianSpanningPermutation

/-! Exhaustive local Hamiltonian states of cubic graph fragments. Each row
lists the three incident edge labels. Intersecting rows must make the same
choice on every shared edge. This enumeration prunes inconsistent partial
assignments before examining the next vertex. -/
namespace HamiltonianGadgetRows
open Finset SimpleGraph Equiv
abbrev Row := ℕ × ℕ × ℕ

def label (r : Row) : Fin 3 → ℕ := ![r.1,r.2.1,r.2.2]
def labels (r : Row) : Finset ℕ := {r.1,r.2.1,r.2.2}
def options (r : Row) : List (Finset ℕ) := [{r.1,r.2.1},{r.1,r.2.2},{r.2.1,r.2.2}]

theorem mem_labels (r : Row) (i : Fin 3) : label r i ∈ labels r := by
  fin_cases i <;> simp [label,labels]

theorem option_of_indices (r : Row) (i j : Fin 3) (h : i≠j) :
    ({label r i,label r j} : Finset ℕ)∈options r := by
  fin_cases i <;> fin_cases j <;> simp_all [label,options,Finset.pair_comm]

def covered : List Row → Finset ℕ
  | [] => ∅
  | r::rs => labels r ∪ covered rs

def models : List Row → List (Finset ℕ)
  | [] => [∅]
  | r::rs => (models rs).flatMap fun prev =>
    ((options r).filter fun next => next ∩ covered rs=prev ∩ labels r).map (· ∪ prev)

theorem exhaustive (rs : List Row) (used : Finset ℕ)
    (h : ∀ r ∈ rs, used ∩ labels r ∈ options r) :
    used ∩ covered rs ∈ models rs := by
  induction rs with
  | nil => simp [covered,models]
  | cons r rs ih =>
    let prev := used ∩ covered rs
    let next := used ∩ labels r
    have hp : prev∈models rs := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    apply List.mem_flatMap.mpr
    refine ⟨prev,hp,List.mem_map.mpr ⟨next,List.mem_filter.mpr ⟨h r (by simp),?_⟩,?_⟩⟩
    · simp [prev,next,inter_assoc,inter_comm,inter_left_comm]
    · ext x; simp [prev,next,covered]; tauto

section Tour
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable (p : Perm V)
def uses (e : Sym2 V) : Prop := ∃ v,e=s(v,p v)

theorem uses_pair (v w : V) : uses p s(v,w) ↔ p v=w ∨ p w=v := by
  constructor
  · rintro ⟨x,h⟩
    rcases Sym2.eq_iff.mp h with ⟨rfl,h⟩|⟨h,rfl⟩
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  · rintro (h|h)
    · exact ⟨v,by rw [h]⟩
    · exact ⟨w,by rw [h,Sym2.eq_swap]⟩

structure Occurrence (rows : List Row) (G : SimpleGraph V) where
  vertex : Fin rows.length ↪ V
  outside : ∃ v, v∉Set.range vertex
  edge : ℕ → Sym2 V
  neighbor : (i : Fin rows.length) → Fin 3 ≃ {w // G.Adj (vertex i) w}
  ends : ∀ i k, edge (label rows[i] k)=s(vertex i,(neighbor i k).val)

noncomputable def selected {rows} (o : Occurrence rows G) : Finset ℕ := by
  classical exact (covered rows).filter (fun e => uses p (o.edge e))

theorem vertex_choice {rs} (o : Occurrence rs G) (hc : 3≤Fintype.card V)
    (hp : p.IsCycleOn (univ : Finset V)) (ha : ∀ v,G.Adj v (p v)) (i : Fin rs.length) :
    selected p o ∩ labels rs[i] ∈ options rs[i] := by
  classical
  let v := o.vertex i
  let f := o.neighbor i
  let l := f.symm ⟨p.symm v,by simpa [v] using (ha (p.symm v)).symm⟩
  let r := f.symm ⟨p v,ha v⟩
  have hl : (f l).val=p.symm v := congrArg Subtype.val (f.apply_symm_apply _)
  have hr : (f r).val=p v := congrArg Subtype.val (f.apply_symm_apply _)
  have hne : l≠r := by
    intro he
    have h₁ := hl.symm.trans ((congrArg (fun a => (f a).val) he).trans hr)
    have h₂ : (p^2) v=v := by simpa [pow_two,Perm.mul_apply] using (congrArg p h₁).symm
    have hd := (hp.pow_apply_eq (mem_univ v)).mp h₂
    rw [card_univ] at hd; have := Nat.le_of_dvd (by decide : 0<2) hd; omega
  have member {x} (hx : x ∈ labels rs[i]) : x∈covered rs := by
    have su (a) (as : List Row) (h : a∈as) : labels a ⊆ covered as := by
      induction as with
      | nil => simp at h
      | cons b bs ih =>
        rcases List.mem_cons.mp h with rfl|hm
        · exact subset_union_left
        · exact (ih hm).trans subset_union_right
    exact su _ _ (List.getElem_mem ..) hx
  have test (k : Fin 3) : label rs[i] k∈selected p o ↔ k=l ∨ k=r := by
    simp only [selected,mem_filter,o.ends,uses_pair,member (mem_labels _ k),true_and]
    change p v=(f k).val ∨ p (f k).val=v ↔ _
    rw [show p (f k).val=v ↔ (f k).val=p.symm v from p.apply_eq_iff_eq_symm_apply,←hr,←hl]
    have inj : Function.Injective (fun k => (f k).val) := Subtype.val_injective.comp f.injective
    rw [inj.eq_iff,inj.eq_iff,eq_comm (a:=r),or_comm]
  have eq : selected p o ∩ labels rs[i]={label rs[i] l,label rs[i] r} := by
    ext x; constructor
    · rintro hx
      obtain ⟨hs,hi⟩ := mem_inter.mp hx
      have ex : ∃ k,x=label rs[i] k := by
        simp only [labels,mem_insert,mem_singleton] at hi
        rcases hi with h|h|h
        · exact ⟨0,h⟩
        · exact ⟨1,h⟩
        · exact ⟨2,h⟩
      obtain ⟨k,rfl⟩ := ex
      rcases (test k).mp hs with rfl|rfl <;> simp
    · simp only [mem_insert,mem_singleton]; rintro (rfl|rfl)
      · exact mem_inter.mpr ⟨(test _).mpr (Or.inl rfl),mem_labels ..⟩
      · exact mem_inter.mpr ⟨(test _).mpr (Or.inr rfl),mem_labels ..⟩
  rw [eq]; exact option_of_indices _ _ _ hne

theorem tour_model {rs} (o : Occurrence rs G) (hc : 3≤Fintype.card V)
    (hp : p.IsCycleOn (univ : Finset V)) (ha : ∀ v,G.Adj v (p v)) : selected p o ∈ models rs := by
  have h := exhaustive rs (selected p o) (by
    intro r hr
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hr
    exact vertex_choice p o hc hp ha ⟨i,hi⟩)
  have sub : selected p o ⊆ covered rs := by classical exact filter_subset _ _
  rwa [inter_eq_left.mpr sub] at h

end Tour
end HamiltonianGadgetRows
