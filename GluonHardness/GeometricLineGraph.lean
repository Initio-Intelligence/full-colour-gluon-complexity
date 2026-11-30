import GluonHardness.GeometricLeadingCoefficient
import Mathlib.Combinatorics.SimpleGraph.LineGraph
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian.Perm

noncomputable section
namespace GeometricHamiltonian.Labels
open SimpleGraph Equiv Finset
variable {m : ℕ} (G : Labels m)

def rootEdge (i : Fin m) : Sym2 (Fin m ⊕ Fin m) :=
  s(Sum.inl (G.left i),Sum.inr (G.right i))
def root : SimpleGraph (Fin m ⊕ Fin m) := fromEdgeSet (Set.range G.rootEdge)

theorem root_edges : G.root.edgeSet=Set.range G.rootEdge := by
  rw [root,edgeSet_fromEdgeSet]
  ext e; constructor
  · exact fun h => h.1
  · rintro ⟨i,rfl⟩
    exact ⟨⟨i,rfl⟩,by simp [rootEdge,Sym2.diagSet,Sym2.mk_isDiag_iff]⟩

def edgeIndex (i : Fin m) : G.root.edgeSet :=
  ⟨G.rootEdge i,by rw [G.root_edges]; exact ⟨i,rfl⟩⟩

theorem edge_bijective : Function.Bijective G.edgeIndex := by
  constructor
  · intro i j h
    have ht := congrArg Subtype.val h
    change G.rootEdge i=G.rootEdge j at ht
    simp [rootEdge,Sym2.eq_iff] at ht
    exact G.simple (Prod.ext ht.1 ht.2)
  · rintro ⟨e,he⟩
    rw [G.root_edges] at he
    obtain ⟨i,rfl⟩ := he
    exact ⟨i,rfl⟩

def labeledLine : SimpleGraph (Fin m) := G.root.lineGraph.comap G.edgeIndex

theorem line_adj (i j : Fin m) : G.labeledLine.Adj i j ↔ i≠j ∧ G.shared (i,j) := by
  rw [labeledLine,SimpleGraph.comap_adj,lineGraph_adj_iff_exists]
  rw [G.edge_bijective.injective.ne_iff]
  simp only [edgeIndex,rootEdge,Sym2.mem_iff,shared]
  constructor
  · rintro ⟨hne,v,h₁,h₂⟩
    refine ⟨hne,?_⟩
    rcases h₁ with rfl|rfl
    · exact Or.inl (by simpa using h₂)
    · exact Or.inr (by simpa using h₂)
  · rintro ⟨hne,h|h⟩
    · exact ⟨hne,Sum.inl (G.left i),Or.inl rfl,Or.inl (congrArg Sum.inl h)⟩
    · exact ⟨hne,Sum.inr (G.right i),Or.inr rfl,Or.inr (congrArg Sum.inr h)⟩

private theorem shared_order (i j : Fin m) : G.shared (ordered i j) ↔ G.shared (i,j) := by
  rcases le_total i j with h|h <;> simp [ordered,shared,h,eq_comm]

private theorem perm_criterion (hm : 3≤m) :
    G.hamiltonian ↔ ∃ p : Perm (Fin m),p.IsCycleOn (univ : Finset (Fin m)) ∧
      ∀ i,G.labeledLine.Adj i (p i) := by
  constructor
  · rintro ⟨C,hc,hg⟩
    obtain ⟨p,hp,rfl⟩ := mem_cycles.mp hc
    refine ⟨p,hp,fun i => (G.line_adj ..).mpr ⟨?_,?_⟩⟩
    · intro heq
      have he := (hp.pow_apply_eq (mem_univ i) (n:=1)).mp (by simpa using heq.symm)
      simp at he; omega
    · exact (G.shared_order ..).mp (hg _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩))
  · rintro ⟨p,hp,ha⟩
    refine ⟨edges p,mem_cycles.mpr ⟨p,hp,rfl⟩,?_⟩
    intro e he; obtain ⟨i,_,rfl⟩ := mem_image.mp he
    exact (G.shared_order ..).mpr (((G.line_adj ..).mp (ha i)).2)

theorem line_hamiltonian (hm : 3≤m) : G.hamiltonian ↔ G.labeledLine.IsHamiltonian := by
  rw [G.perm_criterion hm,SimpleGraph.isHamiltonian_iff_cycleGraph_isContained (by simpa using hm)]
  constructor
  · rintro ⟨p,hp,ha⟩; simpa using SimpleGraph.cycleGraph_isContained_of_isCycleOn hp ha
  · intro h
    have hh : cycleGraph m ⊑ G.labeledLine := by
      convert h using 2 <;> first | exact (Fintype.card_fin m).symm | simp [Fintype.card_fin]
    obtain ⟨f⟩ := hh
    let a : Perm (Fin m) := Equiv.ofBijective f.toHom ⟨f.injective,Finite.surjective_of_injective f.injective⟩
    have hs : (finRotate m).support=univ := support_finRotate_of_le (by omega)
    have hf (i : Fin m) : finRotate m i≠i := Perm.mem_support.mp (hs ▸ mem_univ i)
    have hc : (finRotate m).IsCycleOn Set.univ := by
      convert (isCycle_finRotate_of_le (n:=m) (by omega)).isCycleOn using 1
      ext i; exact ⟨fun _ => hf i,fun _ => Set.mem_univ _⟩
    refine ⟨a*finRotate m*a⁻¹,?_,?_⟩
    · simpa [a.surjective.range_eq] using hc.conj (g:=a)
    · intro i
      obtain ⟨j,rfl⟩ := a.surjective i
      change G.labeledLine.Adj (a j) (a (finRotate m (a.symm (a j))))
      rw [a.symm_apply_apply]
      apply f.toHom.map_adj
      obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le' (show 2≤m by omega)
      subst m
      rw [SimpleGraph.cycleGraph_adj,finRotate_apply]
      exact Or.inr (by abel)

end GeometricHamiltonian.Labels
