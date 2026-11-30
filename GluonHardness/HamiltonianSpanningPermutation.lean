import GluonHardness.HamiltonianBlockExpansion
import GluonHardness.HamiltonianEdgeOrdering
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian.Perm
import Mathlib.Combinatorics.SimpleGraph.LineGraph
import Mathlib.GroupTheory.Perm.Fin

noncomputable section
namespace HamiltonianSpanningPermutation
open SimpleGraph Finset Equiv HamiltonianBlockExpansion
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem of_perm (G : SimpleGraph V) (hc : 3≤Fintype.card V) (p : Perm V)
    (hp : p.IsCycleOn (univ : Finset V)) (ha : ∀ v,G.Adj v (p v)) : G.IsHamiltonian := by
  apply (isHamiltonian_iff_cycleGraph_isContained hc).mpr
  simpa using cycleGraph_isContained_of_isCycleOn hp ha

theorem of_cycle (G : SimpleGraph V) (hc : 3≤Fintype.card V) (h : G.IsHamiltonian) :
    ∃ p : Perm V,p.IsCycleOn (univ : Finset V) ∧ ∀ v,G.Adj v (p v) := by
  classical
  let n := Fintype.card V
  obtain ⟨f⟩ := (isHamiltonian_iff_cycleGraph_isContained hc).mp h
  have hn : Fintype.card (Fin n)=Fintype.card V := Fintype.card_fin _
  let E := Equiv.ofBijective f.toHom ((Fintype.bijective_iff_injective_and_card f.toHom).mpr ⟨f.injective,hn⟩)
  have h₂ : 2≤n := by change 2≤Fintype.card V; omega
  have hf (i : Fin n) : finRotate n i≠i := Perm.mem_support.mp (support_finRotate_of_le h₂ ▸ mem_univ i)
  have hr : (finRotate n).IsCycleOn (univ : Finset (Fin n)) := by
    convert (isCycle_finRotate_of_le h₂).isCycleOn using 1
    ext i; exact ⟨fun _ => hf i,fun _ => mem_univ _⟩
  apply transport E _ hr G.Adj
  intro i
  apply f.toHom.map_adj
  have hrot {k : ℕ} (h : 2≤k) (x : Fin k) : (cycleGraph k).Adj x (finRotate k x) := by
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le' h
    rw [cycleGraph_adj,finRotate_apply]; exact Or.inr (by abel)
  exact hrot h₂ i

theorem line_of_cycle (G : SimpleGraph V) [Fintype G.edgeSet] [DecidableEq G.edgeSet]
    (hc : 3≤Fintype.card V) (he : 3≤Fintype.card G.edgeSet) (h : G.IsHamiltonian) :
    G.lineGraph.IsHamiltonian := by
  obtain ⟨q,hq,ha⟩ := of_cycle G hc h
  obtain ⟨p,hp,hseq⟩ := HamiltonianEdgeOrdering.order (fun e : G.edgeSet => e.val) q hq hc
    (fun v => ⟨⟨s(v,q v),ha v⟩,rfl⟩)
  apply of_perm _ he p hp
  intro e
  refine lineGraph_adj_iff_exists.mpr ⟨?_,hseq e⟩
  intro eq
  have hd := (hp.pow_apply_eq (mem_univ e) (n:=1)).mp (by simpa using eq.symm)
  rw [card_univ] at hd; have := Nat.le_of_dvd (by decide : 0<1) hd; omega

end HamiltonianSpanningPermutation
