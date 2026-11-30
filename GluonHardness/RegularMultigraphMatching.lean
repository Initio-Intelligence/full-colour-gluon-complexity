import Complexity.Algorithms.Lean.MaxFlow.BipartiteMatching
import Mathlib.Tactic

/-! Parallel edges have distinct indices. The matching solver is run on the
support graph, then the least remaining representative of each matched pair is
selected in the multigraph. -/
namespace RegularMultigraphMatching
open Cslib.Algorithms.Lean.MaxFlow
variable {l r m : ℕ}
abbrev Ends (l r m : ℕ) := Fin m → Fin l × Fin r
abbrev Edges (m : ℕ) := Finset (Fin m)

def fiber {α : Type} [DecidableEq α] (S : Edges m) (f : Fin m → α) (v : α) := S.filter (fun k => f k=v)
def Regular (S : Edges m) (e : Ends l r m) (d : ℕ) :=
  (∀ v,(fiber S (fun k => (e k).1) v).card=d) ∧ (∀ v,(fiber S (fun k => (e k).2) v).card=d)

def graph (S : Edges m) (e : Ends l r m) (p : Fin l×Fin r) : Bool := decide (∃ k∈S,e k=p)

def maximum (S : Edges m) (e : Ends l r m) := (bipartiteMatchingM (graph S e)).ret.matching

private theorem count {α : Type} [Fintype α] [DecidableEq α] (S : Edges m) (f : Fin m → α) {d}
    (h : ∀ v,(fiber S f v).card=d) : S.card=Fintype.card α*d := by
  calc
    _ = ∑ v : α,(fiber S f v).card := Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
    _ = _ := by simp [h]

private theorem cover_bound (S : Edges m) (e : Ends l r m) {d} (h : Regular S e d)
    (C : VertexCover (Fin l) (Fin r)) (hc : IsVertexCover (graph S e) C) : S.card≤C.size*d := by
  let L := fiber S (fun k => (e k).1)
  let R := fiber S (fun k => (e k).2)
  have hs : S ⊆ C.left.biUnion L ∪ C.right.biUnion R := by
    intro k hk
    have hg : graph S e (e k)=true := by simp [graph]; exact ⟨k,hk,rfl⟩
    rcases hc _ _ hg with hv|hv
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨_,hv,Finset.mem_filter.mpr ⟨hk,rfl⟩⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨_,hv,Finset.mem_filter.mpr ⟨hk,rfl⟩⟩)
  have a := Finset.card_biUnion_le_card_mul C.left L d (fun i _ => (h.1 i).le)
  have b := Finset.card_biUnion_le_card_mul C.right R d (fun i _ => (h.2 i).le)
  exact (Finset.card_le_card hs).trans ((Finset.card_union_le _ _).trans ((add_le_add a b).trans_eq (Nat.add_mul ..).symm))

theorem perfect (S : Edges m) (e : Ends l r m) {d} (hd : 0<d) (h : Regular S e d) :
    let M := maximum S e
    IsMatching (graph S e) M ∧ M.image Prod.fst=Finset.univ ∧ M.image Prod.snd=Finset.univ := by
  let res := (bipartiteMatchingM (graph S e)).ret
  have hs := bipartiteMatchingM_correct (graph S e)
  change IsMaxMatching _ res.matching ∧ IsMinVertexCover _ res.cover ∧ _ at hs
  have hh := hs.1.1
  have hc := cover_bound S e h res.cover hs.2.1.1
  have he : res.matching.card=res.cover.size := hs.2.2
  have left := count S _ h.1
  have right := count S _ h.2
  simp only [Fintype.card_fin] at left right
  have hl : l≤res.matching.card := Nat.le_of_mul_le_mul_right (left ▸ he ▸ hc) hd
  have hr : r≤res.matching.card := Nat.le_of_mul_le_mul_right (right ▸ he ▸ hc) hd
  refine ⟨hh,?_,?_⟩
  · apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_image_of_injOn]; simpa only [Finset.card_univ,Fintype.card_fin,maximum,res] using hl
    intro ⟨u,v⟩ ha ⟨u',v'⟩ hb eq
    change u=u' at eq; subst u'
    exact Prod.ext rfl (hh.2.1 u v v' ha hb)
  · apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_image_of_injOn]; simpa only [Finset.card_univ,Fintype.card_fin,maximum,res] using hr
    intro ⟨u,v⟩ ha ⟨u',v'⟩ hb eq
    change v=v' at eq; subst v'
    exact Prod.ext (hh.2.2 u u' v ha hb) rfl

end RegularMultigraphMatching
