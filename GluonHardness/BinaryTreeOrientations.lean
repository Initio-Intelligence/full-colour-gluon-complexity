import GluonHardness.MHVPlaneTrees
noncomputable section
namespace Color.BinaryTreeOrientations
open PhysicalColorWordExpansion MHVPlaneTrees TreeAmplitudeModel
abbrev BTree (n : ℕ) := Shape (Fin n)
def least {n} (s : BTree n) := (embed s).minimum

def canon {n} : BTree n → BTree n
  | .leaf i => .leaf i
  | .join t u => if least t<least u then .join (canon t) (canon u) else .join (canon u) (canon t)

theorem least_join {n} (t u : BTree n) : least (.join t u)=min (least t) (least u) := rfl
@[simp] theorem least_canon {n} (s : BTree n) : least (canon s)=least s := by
  induction s with
  | leaf i => rfl
  | join t u ht hu => unfold canon; split <;> simp [least_join,ht,hu,min_comm]

theorem labels_canon {n} (s : BTree n) : (labels (canon s)).Perm (labels s) := by
  induction s with
  | leaf i => rfl
  | join t u ht hu =>
    unfold canon; split
    · exact ht.append hu
    · exact (hu.append ht).trans List.perm_append_comm

theorem has_least {n} (s : BTree n) : ∃ i∈labels s,i.val=least s := by
  induction s with
  | leaf i => exact ⟨i,by simp [labels],rfl⟩
  | join t u ht hu =>
    obtain ⟨i,hi,he⟩ := ht; obtain ⟨j,hj,hf⟩ := hu
    rcases le_total (least t) (least u) with h|h
    · exact ⟨i,List.mem_append_left _ hi,by rw [least_join,min_eq_left h,he]⟩
    · exact ⟨j,List.mem_append_right _ hj,by rw [least_join,min_eq_right h,hf]⟩

theorem least_ne {n} {t u : BTree n} (h : (labels (.join t u)).Nodup) : least t≠least u := by
  obtain ⟨i,hi,he⟩ := has_least t; obtain ⟨j,hj,hf⟩ := has_least u
  intro hh
  have eq : i=j := Fin.ext (he.trans (hh.trans hf.symm))
  exact (List.disjoint_left.mp (List.nodup_append'.mp h).2.2) hi (eq ▸ hj)

theorem canonical {n} (s : BTree n) (h : (labels s).Nodup) : (embed (canon s)).Canonical := by
  induction s with
  | leaf i => trivial
  | join t u ht hu =>
    have hn := List.nodup_append'.mp h
    have hne := least_ne h
    unfold canon; split <;> rename_i hh
    · exact ⟨ht hn.1,hu hn.2.1,by change least (canon t)<least (canon u); simpa using hh⟩
    · exact ⟨hu hn.2.1,ht hn.1,by change least (canon u)<least (canon t); simp only [least_canon]; omega⟩

theorem canon_fixed {n} (s : BTree n) (h : (embed s).Canonical) : canon s=s := by
  induction s with
  | leaf _ => rfl
  | join t u ht hu =>
    change (embed t).Canonical ∧ (embed u).Canonical ∧ least t<least u at h
    rw [canon,if_pos h.2.2,ht h.1,hu h.2.1]

def pairs {n} (A B : Finset (BTree n)) : Finset (BTree n) :=
  (A ×ˢ B).image (fun z => .join z.1 z.2)
@[simp] theorem join_mem {n} (s t : BTree n) (A B : Finset (BTree n)) :
    Shape.join s t∈pairs A B ↔ s∈A ∧ t∈B := by simp [pairs]
@[simp] theorem leaf_not_mem {n} (i : Fin n) (A B : Finset (BTree n)) : Shape.leaf i∉pairs A B := by simp [pairs]

theorem sum_pairs {n} {M : Type*} [AddCommMonoid M] (A B : Finset (BTree n)) (f : BTree n → M) :
    ∑ s∈pairs A B,f s=∑ t∈A,∑ u∈B,f (.join t u) := by
  rw [pairs,Finset.sum_image,Finset.sum_product]
  rintro ⟨t,u⟩ _ ⟨t',u'⟩ _ h; simpa using h

def variants {n} : BTree n → Finset (BTree n)
  | .leaf i => {.leaf i}
  | .join t u => pairs (variants t) (variants u) ∪ pairs (variants u) (variants t)

theorem same_leaves {n} {s t : BTree n} (h : t∈variants s) : (labels t).Perm (labels s) := by
  induction s generalizing t with
  | leaf i => simp only [variants,Finset.mem_singleton] at h; subst t; rfl
  | join l r hl hr =>
    cases t with
    | leaf i => simp [variants] at h
    | join t u =>
      simp only [variants,Finset.mem_union,join_mem] at h
      rcases h with h|h
      · exact (hl h.1).append (hr h.2)
      · exact ((hr h.1).append (hl h.2)).trans List.perm_append_comm

theorem same_least {n} {s t : BTree n} (h : t∈variants s) : least t=least s := by
  have he : (labels t).toFinset=(labels s).toFinset := by ext i; simpa using (same_leaves h).mem_iff (a:=i)
  have h₁ := TreePartitions.tree_minimum (embed t)
  have h₂ := TreePartitions.tree_minimum (embed s)
  rw [embed_labels,he,←embed_labels s,h₂] at h₁
  change (least s:WithTop ℕ)=least t at h₁
  exact_mod_cast h₁.symm

theorem disjoint_pairs {n} (t u : BTree n) (hne : least t≠least u) :
    Disjoint (pairs (variants t) (variants u)) (pairs (variants u) (variants t)) := by
  apply Finset.disjoint_left.mpr; intro s
  cases s with
  | leaf i => simp
  | join l r => simp only [join_mem]; intro h h'; exact hne ((same_least h.1).symm.trans (same_least h'.1))

theorem canon_mem {n} (s : BTree n) : s∈variants (canon s) := by
  induction s with
  | leaf i => simp [canon,variants]
  | join t u ht hu => unfold canon; split <;> simp [variants,ht,hu]

theorem variants_canon {n} (s t : BTree n) (h : (embed s).Canonical) (ht : t∈variants s) : canon t=s := by
  induction s generalizing t with
  | leaf i => simp only [variants,Finset.mem_singleton] at ht; subst t; rfl
  | join l r hl hr =>
    change (embed l).Canonical ∧ (embed r).Canonical ∧ least l<least r at h
    cases t with
    | leaf i => simp [variants] at ht
    | join t u =>
      simp only [variants,Finset.mem_union,join_mem] at ht
      rcases ht with ht|ht
      · rw [canon,if_pos (by rw [same_least ht.1,same_least ht.2]; exact h.2.2),hl _ h.1 ht.1,hr _ h.2.1 ht.2]
      · rw [canon,if_neg (by rw [same_least ht.1,same_least ht.2]; exact not_lt_of_gt h.2.2),
          hl _ h.1 ht.2,hr _ h.2.1 ht.1]

def sign {n} : BTree n → ℂ
  | .leaf _ => 1
  | .join t u => (if least t<least u then 1 else -1)*sign t*sign u

end Color.BinaryTreeOrientations
