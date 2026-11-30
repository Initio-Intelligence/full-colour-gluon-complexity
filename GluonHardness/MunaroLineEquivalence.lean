import GluonHardness.MunaroHexagon

noncomputable section
namespace MunaroHexagon.Cubic
open SimpleGraph Finset Equiv
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} (c : Cubic G)
attribute [local instance] Classical.propDecidable

private theorem neighbor_injective (v : V) : Function.Injective (c.neighbor v) :=
  Subtype.val_injective.comp (c.port v).injective

def spoke (v : V) (i : Fin 3) : c.graph.edgeSet :=
  ⟨s((v,Site.hub),(v,Site.joint i)),Or.inl ⟨rfl,trivial⟩⟩

def externalEdge (v : V) (i : Fin 3) : c.graph.edgeSet :=
  let w := c.neighbor v i
  let h : G.Adj v w := (c.port v i).property
  ⟨s((v,Site.port i),(w,Site.port (c.label h.symm))),
    Or.inr ⟨i,c.label h.symm,rfl,rfl,rfl,c.neighbor_label _⟩⟩

theorem ports_bound (v : V) :
    (HamiltonianLineContraction.ports (fun e : c.graph.edgeSet => e.val) Prod.fst v).card≤3 := by
  classical
  let S := univ.image (c.externalEdge v)
  have sub : HamiltonianLineContraction.ports (fun e : c.graph.edgeSet => e.val) Prod.fst v ⊆ S := by
    intro e he
    simp only [HamiltonianLineContraction.ports, Finset.mem_filter, Finset.mem_univ, true_and] at he
    obtain ⟨a,ha,b,hb,rfl,hn⟩ := he
    have ne : a≠b := fun h => hn (congrArg Prod.fst h)
    have eq := (Sym2.mem_and_mem_iff ne).mp ⟨ha,hb⟩
    change e.val = s(a,b) at eq
    have h := e.property
    rw [eq] at h
    change c.graph.Adj a b at h
    rcases h with ⟨h,_⟩|⟨i,j,hai,hbj,hw,hv⟩
    · exact (hn h).elim
    · apply mem_image.mpr
      refine ⟨i,mem_univ _,Subtype.ext ?_⟩
      rw [eq]
      obtain ⟨v,x⟩ := a; obtain ⟨w,y⟩ := b
      change x=Site.port i at hai; change y=Site.port j at hbj
      change c.neighbor v i=w at hw
      subst x; subst y; subst w
      have ht : G.Adj v (c.neighbor v i) := (c.port v i).property
      have lab : c.label ht.symm=j := neighbor_injective c _ ((c.neighbor_label _).trans hv.symm)
      simp [externalEdge,lab]
  exact (card_le_card sub).trans (card_image_le.trans_eq (by simp))

theorem enough_edges (hc : 3≤Fintype.card V) : 3≤Fintype.card c.graph.edgeSet := by
  classical
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp (show 0<Fintype.card V by omega)
  have inj : Function.Injective (c.spoke v) := by
    intro i j h
    have he := congrArg Subtype.val h
    simpa [spoke,Sym2.eq_iff] using he
  simpa using Fintype.card_le_of_injective _ inj

theorem equivalence (hc : 3≤Fintype.card V) : G.IsHamiltonian ↔ c.graph.lineGraph.IsHamiltonian := by
  classical
  have he := enough_edges c hc
  constructor
  · intro h
    apply HamiltonianSpanningPermutation.line_of_cycle _ _ he (c.forward hc h)
    rw [Fintype.card_prod,show Fintype.card Site=7 by decide]; omega
  · intro h
    obtain ⟨p,hp,ha⟩ := HamiltonianSpanningPermutation.of_cycle _ he h
    apply HamiltonianLineContraction.sound (fun e : c.graph.edgeSet => e.val) Prod.fst G hc _ (ports_bound c)
      _ hp (fun e => (lineGraph_adj_iff_exists.mp (ha e)).2)
    · intro v
      refine ⟨c.spoke v 0,fun x hx => ?_⟩
      rcases Sym2.mem_iff.mp hx with rfl|rfl <;> rfl
    · intro e a ha b hb hn
      have eq := (Sym2.mem_and_mem_iff (show a≠b from fun h => hn (congrArg Prod.fst h))).mp ⟨ha,hb⟩
      have hab := e.property
      rw [eq] at hab
      change c.graph.Adj a b at hab
      rcases hab with ⟨hv,_⟩|⟨i,_,_,_,hv,_⟩
      · exact (hn hv).elim
      · have hadj : G.Adj a.1 (c.neighbor a.1 i) := (c.port a.1 i).property
        rwa [hv] at hadj

end MunaroHexagon.Cubic
