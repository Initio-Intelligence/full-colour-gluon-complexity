import GluonHardness.BinaryTreeOrientations
noncomputable section
namespace Color.OrderedDiagramSets
open PhysicalColorWordExpansion MHVPlaneTrees TreeAmplitudeModel BinaryTreeOrientations

def planar {n} (w : List (Fin n)) : Finset (BTree n) :=
  ((treesUpTo n w.length).image shape).filter (fun s => labels s=w)

@[simp] theorem mem_planar {n} (s : BTree n) (w : List (Fin n)) : s∈planar w ↔ labels s=w := by
  rw [planar,Finset.mem_filter]; constructor
  · exact And.right
  · intro h; refine ⟨Finset.mem_image.mpr ⟨embed s,?_,shape_embed _⟩,h⟩
    rw [mem_treesUpTo,←h,←embed_labels]; exact Nat.le_of_lt (embed s).height_lt_leaves

theorem len_pos {n} (s : BTree n) : 0<(labels s).length := by
  simpa using (embed s).leaves_nonempty

@[simp] theorem planar_single {n} (i : Fin n) : planar [i]={Shape.leaf i} := by
  ext s; rw [mem_planar,Finset.mem_singleton]; cases s with
  | leaf j => simp [labels]
  | join l r =>
    have hl := len_pos l; have hr := len_pos r
    constructor
    · intro h; have hh := congrArg List.length h; simp [labels] at hh; omega
    · intro h; contradiction

def segment {n} (f : ℕ → Fin n) (b k : ℕ) := (List.range' b k).map f
@[simp] theorem segment_length {n} (f : ℕ → Fin n) (b k : ℕ) : (segment f b k).length=k := by simp [segment]
@[simp] theorem segment_single {n} (f : ℕ → Fin n) (b : ℕ) : segment f b 1=[f b] := by simp [segment,List.range']
theorem segment_add {n} (f : ℕ → Fin n) (b i j : ℕ) : segment f b (i+j)=segment f b i++segment f (b+i) j := by
  simp [segment,←List.map_append]

/-- Split a leaf word into every pair of nonempty consecutive subwords. -/
theorem decomposition {n k} (w : List (Fin n)) (hw : w.length=k+2) (L R : Fin (k+1) → List (Fin n))
    (len : ∀ j,(L j).length=j.val+1) (cut : ∀ j,L j++R j=w) :
    planar w=Finset.univ.biUnion (fun j => pairs (planar (L j)) (planar (R j))) := by
  ext s
  cases s with
  | leaf i =>
    simp only [mem_planar,Finset.mem_biUnion,leaf_not_mem,and_false,exists_false,iff_false,labels]
    intro h; have hh := congrArg List.length h; simp at hh; omega
  | join l r =>
    simp only [mem_planar,Finset.mem_biUnion,Finset.mem_univ,true_and,join_mem,labels]
    constructor
    · intro h
      have hl := len_pos l; have hr := len_pos r
      have H := congrArg List.length h; rw [List.length_append,hw] at H
      let j : Fin (k+1) := ⟨(labels l).length-1,by omega⟩
      exact ⟨j,List.append_inj (h.trans (cut j).symm) (by rw [len]; dsimp [j]; omega)⟩
    · rintro ⟨j,h₁,h₂⟩; rw [h₁,h₂,cut]

theorem sum_split {n k} {M : Type*} [AddCommMonoid M] (w : List (Fin n)) (hw : w.length=k+2)
    (L R : Fin (k+1) → List (Fin n)) (len : ∀ j,(L j).length=j.val+1) (cut : ∀ j,L j++R j=w)
    (F : BTree n → M) :
    ∑ s∈planar w,F s=∑ j : Fin (k+1),∑ l∈planar (L j),∑ r∈planar (R j),F (.join l r) := by
  rw [decomposition w hw L R len cut,Finset.sum_biUnion]
  · simp only [sum_pairs]
  · intro i _ j _ hij; apply Finset.disjoint_left.mpr; intro s
    cases s with
    | leaf a => simp
    | join l r =>
      simp only [join_mem,mem_planar]; intro hi hj
      have he := congrArg List.length (hi.1.symm.trans hj.1)
      rw [len,len] at he; exact hij (Fin.ext (by omega))

def allForms {n} (S : Finset (Fin n)) : Finset (BTree n) :=
  ((treesUpTo n S.card).image shape).filter (fun s => (labels s).Nodup ∧ (labels s).toFinset=S)

@[simp] theorem mem_forms {n} (s : BTree n) (S : Finset (Fin n)) :
    s∈allForms S ↔ (labels s).Nodup ∧ (labels s).toFinset=S := by
  rw [allForms,Finset.mem_filter]; constructor
  · exact And.right
  · rintro ⟨hn,hs⟩; refine ⟨Finset.mem_image.mpr ⟨embed s,?_,shape_embed _⟩,hn,hs⟩
    rw [mem_treesUpTo,←hs,List.toFinset_card_of_nodup hn,←embed_labels]; exact Nat.le_of_lt (embed s).height_lt_leaves

def oriented {n} (t : TreeAmplitudeModel.Tree n) : Finset (BTree n) := if embed (shape t)=t then variants (shape t) else ∅

theorem classify {n} (S : Finset (Fin n)) : allForms S=(diagrams S).biUnion oriented := by
  ext s; rw [mem_forms,Finset.mem_biUnion]; constructor
  · rintro ⟨hn,hs⟩
    have he : (labels (canon s)).toFinset=(labels s).toFinset := by ext i; simpa using (labels_canon s).mem_iff (a:=i)
    refine ⟨embed (canon s),(mem_diagrams ..).mpr ⟨canonical s hn,?_,?_⟩,?_⟩
    · simpa using (labels_canon s).nodup_iff.mpr hn
    · simpa using he.trans hs
    · simpa [oriented] using canon_mem s
  · rintro ⟨t,ht,ho⟩
    have hh := (mem_diagrams ..).mp ht
    unfold oriented at ho
    split at ho
    next he =>
      have hp := same_leaves ho
      have he' := congrArg Tree.leaves he; rw [embed_labels] at he'
      rw [he'] at hp
      refine ⟨hp.nodup_iff.mpr hh.2.1,?_⟩; rw [←hh.2.2]; ext i; simpa using hp.mem_iff (a:=i)
    next => simp at ho

theorem sum_classify {n} {M : Type*} [AddCommMonoid M] (S : Finset (Fin n)) (F : BTree n → M) :
    ∑ s∈allForms S,F s=∑ t∈diagrams S,∑ s∈oriented t,F s := by
  rw [classify,Finset.sum_biUnion]; intro t ht u hu hne; apply Finset.disjoint_left.mpr; intro s hs hs'
  unfold oriented at hs hs'
  split at hs <;> rename_i ht'
  · split at hs' <;> rename_i hu'
    · have He (x : TreeAmplitudeModel.Tree n) (hx : x∈diagrams S) (h : embed (shape x)=x)
          (hm : s∈variants (shape x)) : embed (canon s)=x := by
        rw [variants_canon _ _ (by rw [h]; exact ((mem_diagrams ..).mp hx).1) hm,h]
      exact hne ((He t ht ht' hs).symm.trans (He u hu hu' hs'))
    · simp at hs'
  · simp at hs

end Color.OrderedDiagramSets
