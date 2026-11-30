import GluonHardness.HamiltonianThreePorts
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian.Perm
import Mathlib.Combinatorics.SimpleGraph.LineGraph

/-! A spanning cycle in the line graph induces a spanning cycle among the
owner gadgets if each gadget has an internal edge and at most three edges
joining it to other owners. -/
noncomputable section
namespace HamiltonianLineContraction
open Finset Equiv SimpleGraph
variable {I X V : Type*} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
variable (ends : I → Sym2 X) (site : X → V) (base : SimpleGraph V)

attribute [local instance] Classical.propDecidable

def ports (v : V) := (univ : Finset I).filter fun e =>
  ∃ a∈ends e,∃ b∈ends e,site a=v ∧ site a≠site b

theorem sound (hc : 3≤Fintype.card V) (hin : ∀ v,∃ e,∀ x∈ends e,site x=v)
    (hport : ∀ v,(ports ends site v).card≤3)
    (hlink : ∀ e,∀ a∈ends e,∀ b∈ends e,site a≠site b → base.Adj (site a) (site b))
    {p : Perm I} (hp : p.IsCycleOn (univ : Finset I))
    (sequential : ∀ i,∃ x,x∈ends i ∧ x∈ends (p i)) : base.IsHamiltonian := by
  classical
  haveI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  choose join h₁ h₂ using sequential
  let owner := fun i => site (join i)
  have hs (v : V) : ∃ i,owner i=v := by
    obtain ⟨i,he⟩ := hin v
    exact ⟨i,he _ (h₁ i)⟩
  have hb (v : V) : (HamiltonianThreePorts.boundary p owner v).card≤3 := by
    refine le_trans ?_ (hport v)
    apply card_le_card_of_injOn p
    · intro i hi
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      rcases mem_union.mp hi with ho|hi
      · obtain ⟨he,hn⟩ := (mem_filter.mp ho).2
        exact ⟨join i,h₂ i,join (p i),h₁ _,he,fun h => hn (h.symm.trans he)⟩
      · obtain ⟨hn,he⟩ := (mem_filter.mp hi).2
        exact ⟨join (p i),h₁ _,join i,h₂ i,he,fun h => hn (h.symm.trans he)⟩
    · exact p.injective.injOn
  obtain ⟨q,hq,hedge⟩ := HamiltonianThreePorts.contract p owner hp hs hb
  have hadj (v : V) : base.Adj v (q v) := by
    obtain ⟨i,hi,hj,hn⟩ := hedge v
    have hd : owner i≠owner (p i) := by rw [hi,hj]; exact hn.symm
    have h := hlink (p i) (join i) (h₂ i) (join (p i)) (h₁ _) hd
    change base.Adj (owner i) (owner (p i)) at h
    rwa [hi,hj] at h
  apply (isHamiltonian_iff_cycleGraph_isContained hc).mpr
  simpa using cycleGraph_isContained_of_isCycleOn hq hadj

end HamiltonianLineContraction
