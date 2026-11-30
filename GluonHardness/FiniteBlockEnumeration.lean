import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.OfFn
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.BigOperators.Fin

/-! Executable finite enumeration of dependent blocks, using list indices
rather than a choice-based Fintype enumeration. -/
namespace FiniteBlockEnumeration

def block {e : Nat} (n : Fin e → Nat) (i : Fin e) : List (Σ i : Fin e,Fin (n i)) :=
  List.ofFn (fun j => ⟨i,j⟩)
def items {e : Nat} (n : Fin e → Nat) : List (Σ i : Fin e,Fin (n i)) :=
  (List.ofFn (block n)).flatten

theorem block_nodup {e : Nat} (n : Fin e → Nat) (i : Fin e) : (block n i).Nodup := by
  apply List.nodup_ofFn.mpr
  intro a b h
  exact eq_of_heq (Sigma.mk.inj_iff.mp h).2

theorem block_disjoint {e : Nat} (n : Fin e → Nat) (i j : Fin e) (hij : i≠j) :
    List.Disjoint (block n i) (block n j) := by
  intro a ha hb
  obtain ⟨x,hx⟩ := List.mem_ofFn.mp ha
  obtain ⟨y,hy⟩ := List.mem_ofFn.mp hb
  exact hij (congrArg Sigma.fst (hx.trans hy.symm))

theorem items_nodup {e : Nat} (n : Fin e → Nat) : (items n).Nodup := by
  apply List.nodup_flatten.mpr
  constructor
  · intro l hl
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hl
    exact block_nodup n i
  · apply List.pairwise_ofFn.mpr
    intro i j h
    exact block_disjoint n i j (ne_of_lt h)

theorem mem_items {e : Nat} (n : Fin e → Nat) (d : Σ i : Fin e,Fin (n i)) : d∈items n := by
  apply List.mem_flatten.mpr
  refine ⟨block n d.1,List.mem_ofFn.mpr ⟨d.1,rfl⟩,?_⟩
  exact List.mem_ofFn.mpr ⟨d.2,rfl⟩

theorem items_length {e : Nat} (n : Fin e → Nat) : (items n).length=∑ i : Fin e,n i := by
  simp [items,block,List.length_flatten,List.map_ofFn,List.sum_ofFn]

/-- Both directions compute: lookup by list index, and inverse by idxOf. -/
def equivalence {e : Nat} (n : Fin e → Nat) : (Σ i : Fin e,Fin (n i)) ≃ Fin (∑ i : Fin e,n i) :=
  ((items_nodup n).getEquivOfForallMemList (items n) (mem_items n)).symm.trans (finCongr (items_length n))

#print axioms equivalence
end FiniteBlockEnumeration
