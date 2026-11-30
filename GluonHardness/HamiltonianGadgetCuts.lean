import GluonHardness.HamiltonianGadgetRows

namespace HamiltonianGadgetRows
open Finset SimpleGraph Equiv
def owners (rs : List Row) (s : Finset ℕ) (e : ℕ) : Finset (Fin rs.length) :=
  univ.filter fun i => i.val∈s ∧ e∈labels rs[i]

def cutEdges (rs : List Row) (s : Finset ℕ) : Finset ℕ :=
  (covered rs).filter fun e => (owners rs s e).card=1

private theorem exits {V : Type*} [Fintype V] [DecidableEq V] (p : Perm V)
    (hp : p.IsCycleOn (univ : Finset V)) (a : Finset V) {u w : V} (hu : u∈a) (hw : w∉a) :
    ∃ x∈a,p x∉a := by
  by_contra! h
  have hs (k : ℕ) : (p^k) u∈a := by
    induction k with
    | zero => simpa using hu
    | succ k ih => rw [pow_succ',Perm.mul_apply]; exact h _ ih
  obtain ⟨k,_,he⟩ := hp.exists_pow_eq (mem_univ u) (mem_univ w)
  exact hw (he ▸ hs k)

theorem label_index {r : Row} {e : ℕ} (h : e∈labels r) : ∃ k,e=label r k := by
  simp only [labels,mem_insert,mem_singleton] at h
  rcases h with h|h|h
  · exact ⟨0,h⟩
  · exact ⟨1,h⟩
  · exact ⟨2,h⟩

theorem cover_contains (rs : List Row) {r : Row} (hr : r∈rs) : labels r ⊆ covered rs := by
  induction rs with
  | nil => simp at hr
  | cons a as ih =>
    rcases List.mem_cons.mp hr with rfl|ha
    · exact subset_union_left
    · exact (ih ha).trans subset_union_right

theorem tour_cut {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {rs} (o : Occurrence rs G) (p : Perm V) (hp : p.IsCycleOn (univ : Finset V))
    (ha : ∀ v,G.Adj v (p v)) (s : Finset ℕ) (hs : ∃ i : Fin rs.length,i.val∈s) :
    ((selected p o) ∩ cutEdges rs s).Nonempty := by
  classical
  let nodes : Finset (Fin rs.length) := univ.filter fun i => i.val∈s
  let a := nodes.image o.vertex
  obtain ⟨u,hu⟩ := hs
  obtain ⟨w,hw⟩ := o.outside
  have hv : o.vertex u∈a := mem_image.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,hu⟩,rfl⟩
  have hw' : w∉a := by rintro hx; obtain ⟨i,_,hi⟩ := mem_image.mp hx; exact hw ⟨i,hi⟩
  obtain ⟨x,hx,hn⟩ := exits p hp a hv hw'
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  let k := (o.neighbor i).symm ⟨p (o.vertex i),ha _⟩
  let e := label rs[i] k
  have he : o.edge e=s(o.vertex i,p (o.vertex i)) := by
    rw [show e=label rs[i] k by rfl,o.ends]
    exact congrArg (fun x => s(o.vertex i,x)) (congrArg Subtype.val ((o.neighbor i).apply_symm_apply _))
  have cov : e∈covered rs := cover_contains rs (List.getElem_mem ..) (mem_labels _ k)
  have hown : owners rs s e={i} := by
    ext j
    simp only [owners,mem_filter,mem_univ,true_and,mem_singleton]
    constructor
    · rintro ⟨hj,hmem⟩
      obtain ⟨l,hl⟩ := label_index hmem
      have h : o.vertex j∈s(o.vertex i,p (o.vertex i)) := by
        rw [←he,hl,o.ends]
        exact Sym2.mem_mk_left ..
      rcases Sym2.mem_iff.mp h with h|h
      · exact o.vertex.injective h
      · exact (hn (mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩,h⟩)).elim
    · rintro rfl
      exact ⟨(mem_filter.mp hi).2,mem_labels _ k⟩
  refine ⟨e,mem_inter.mpr ⟨?_,?_⟩⟩
  · simp only [selected,mem_filter]; exact ⟨cov,_,he⟩
  · simp [cutEdges,cov,hown]

end HamiltonianGadgetRows
