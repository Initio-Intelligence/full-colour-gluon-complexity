import GluonHardness.TreeAmplitudeModel

/-! Canonical root cuts of the actual finite tree-diagram sum. -/
noncomputable section
namespace Color.TreePartitions
open TreeAmplitudeModel FourGluonSeed

abbrev Diagram {n : ℕ} (S : Finset (Fin n)) := ↥(diagrams S)

/-- The minimum label of a finite leaf set; the empty set has value infinity. -/
def minimumLabel {n : ℕ} (S : Finset (Fin n)) : WithTop ℕ :=
  S.inf fun i => (i.val : WithTop ℕ)

theorem tree_minimum {n : ℕ} (t : Tree n) :
    minimumLabel t.leaves.toFinset = (t.minimum : WithTop ℕ) := by
  have hm (a b : ℕ) : min (a : WithTop ℕ) b = ((min a b : ℕ) : WithTop ℕ) := by
    by_cases h : a ≤ b
    · rw [min_eq_left (show (a : WithTop ℕ) ≤ b by exact_mod_cast h), min_eq_left h]
    · have h' : b ≤ a := le_of_lt (lt_of_not_ge h)
      rw [min_eq_right (show (b : WithTop ℕ) ≤ a by exact_mod_cast h'), min_eq_right h']
  induction t with
  | leaf i => simp [minimumLabel, Tree.leaves, Tree.minimum]
  | cubic t u ht hu =>
      simpa only [Tree.leaves, List.toFinset_append, minimumLabel, Finset.inf_union,
        Tree.minimum, hm] using congrArg₂ min ht hu
  | quartic t u v ht hu hv =>
      simpa only [Tree.leaves, List.toFinset_append, minimumLabel, Finset.inf_union,
        Tree.minimum, hm] using congrArg₂ min (congrArg₂ min ht hu) hv

theorem tree_leafset_nonempty {n : ℕ} (t : Tree n) : t.leaves.toFinset.Nonempty := by
  have h := t.leaves_nonempty
  cases hl : t.leaves with
  | nil => simp [hl] at h
  | cons i l => exact ⟨i, by simp⟩

theorem tree_momentum_sum {n : ℕ} (p : Fin n → R4) (t : Tree n) :
    t.momentum p = (t.leaves.map p).sum := by
  induction t with
  | leaf i => simp [Tree.momentum, Tree.leaves]
  | cubic t u ht hu => simp [Tree.momentum, Tree.leaves, ht, hu]
  | quartic t u v ht hu hv => simp [Tree.momentum, Tree.leaves, ht, hu, hv, add_assoc]

theorem list_disjoint_iff {n : ℕ} (l k : List (Fin n)) :
    List.Disjoint l k ↔ Disjoint l.toFinset k.toFinset := by
  simp [List.disjoint_left, Finset.disjoint_left]

theorem cubic_children {n : ℕ} (S : Finset (Fin n)) (t u : Tree n)
    (h : Tree.cubic t u ∈ diagrams S) :
    t ∈ diagrams t.leaves.toFinset ∧ u ∈ diagrams u.leaves.toFinset ∧
    Disjoint t.leaves.toFinset u.leaves.toFinset ∧
    t.leaves.toFinset ∪ u.leaves.toFinset = S ∧ t.minimum < u.minimum := by
  rw [mem_diagrams] at h
  have hn := List.nodup_append'.mp h.2.1
  exact ⟨(mem_diagrams _ _).mpr ⟨h.1.1,hn.1,rfl⟩,
    (mem_diagrams _ _).mpr ⟨h.1.2.1,hn.2.1,rfl⟩,
    (list_disjoint_iff _ _).mp hn.2.2, by simpa [Tree.leaves] using h.2.2,h.1.2.2⟩

theorem cubic_assemble {n : ℕ} (S A B : Finset (Fin n)) (t : Diagram A) (u : Diagram B)
    (hd : Disjoint A B) (hu : A ∪ B = S)
    (ho : minimumLabel A < minimumLabel B) : Tree.cubic t u ∈ diagrams S := by
  have ht := (mem_diagrams A t).mp t.property
  have ht' := ht.2.2
  have hv := (mem_diagrams B u).mp u.property
  have hv' := hv.2.2
  apply (mem_diagrams _ _).mpr
  refine ⟨⟨ht.1,hv.1,?_⟩,?_,?_⟩
  · rw [← ht', ← hv', tree_minimum, tree_minimum] at ho
    exact_mod_cast ho
  · exact List.nodup_append'.mpr ⟨ht.2.1,hv.2.1,
      (list_disjoint_iff _ _).mpr (by simpa [ht',hv'] using hd)⟩
  · simpa only [Tree.leaves, List.toFinset_append, ht', hv'] using hu

/-- Actual unordered binary partitions represented by increasing least labels. -/
abbrev BinaryPartition {n : ℕ} (S : Finset (Fin n)) :=
  {P : Finset (Fin n) × Finset (Fin n) // P.1.Nonempty ∧ P.2.Nonempty ∧
    Disjoint P.1 P.2 ∧ P.1 ∪ P.2 = S ∧ minimumLabel P.1 < minimumLabel P.2}

abbrev CubicCut {n : ℕ} (S : Finset (Fin n)) :=
  {p : Tree n × Tree n // Tree.cubic p.1 p.2 ∈ diagrams S}

abbrev QuarticCut {n : ℕ} (S : Finset (Fin n)) :=
  {p : (Tree n × Tree n) × Tree n // Tree.quartic p.1.1 p.1.2 p.2 ∈ diagrams S}

abbrev LeafCut {n : ℕ} (S : Finset (Fin n)) :=
  {i : Fin n // Tree.leaf i ∈ diagrams S}

instance {n : ℕ} (S : Finset (Fin n)) : Finite (CubicCut S) :=
  Finite.of_injective (fun p => (⟨Tree.cubic p.val.1 p.val.2,p.property⟩ : Diagram S))
    (by intro p q h; apply Subtype.ext; have hh := congrArg Subtype.val h; simpa [Prod.ext_iff] using hh)

instance {n : ℕ} (S : Finset (Fin n)) : Finite (QuarticCut S) :=
  Finite.of_injective (fun p => (⟨Tree.quartic p.val.1.1 p.val.1.2 p.val.2,p.property⟩ : Diagram S))
    (by
      intro p q h
      apply Subtype.ext
      have hh := congrArg Subtype.val h
      simpa [Prod.ext_iff, and_assoc] using hh)

instance {n : ℕ} (S : Finset (Fin n)) : Fintype (CubicCut S) := Fintype.ofFinite _
instance {n : ℕ} (S : Finset (Fin n)) : Fintype (QuarticCut S) := Fintype.ofFinite _

/-- Root cutting is a genuine bijection, so the sum acquires no symmetry factors. -/
def rootCutEquiv {n : ℕ} (S : Finset (Fin n)) :
    Diagram S ≃ LeafCut S ⊕ (CubicCut S ⊕ QuarticCut S) where
  toFun t := match t with
    | ⟨.leaf i,h⟩ => .inl ⟨i,h⟩
    | ⟨.cubic t u,h⟩ => .inr (.inl ⟨(t,u),h⟩)
    | ⟨.quartic t u v,h⟩ => .inr (.inr ⟨((t,u),v),h⟩)
  invFun r := match r with
    | .inl ⟨i,h⟩ => ⟨.leaf i,h⟩
    | .inr (.inl ⟨(t,u),h⟩) => ⟨.cubic t u,h⟩
    | .inr (.inr ⟨((t,u),v),h⟩) => ⟨.quartic t u v,h⟩
  left_inv := by rintro ⟨t,h⟩; cases t <;> rfl
  right_inv := by rintro (⟨i,h⟩ | (⟨⟨t,u⟩,h⟩ | ⟨⟨⟨t,u⟩,v⟩,h⟩)) <;> rfl

/-- Each binary cut has an actual disjoint leaf-set partition. -/
def cubicPartition {n : ℕ} {S : Finset (Fin n)} (c : CubicCut S) : BinaryPartition S :=
  ⟨(c.val.1.leaves.toFinset,c.val.2.leaves.toFinset),
    tree_leafset_nonempty c.val.1, tree_leafset_nonempty c.val.2,
    (cubic_children S _ _ c.property).2.2.1,
    (cubic_children S _ _ c.property).2.2.2.1, by
      rw [tree_minimum, tree_minimum]
      exact_mod_cast (cubic_children S _ _ c.property).2.2.2.2⟩

/-- A cut is exactly a canonical subset partition and independent child diagrams. -/
def cubicPartitionEquiv {n : ℕ} (S : Finset (Fin n)) :
    CubicCut S ≃ Σ P : BinaryPartition S, Diagram P.val.1 × Diagram P.val.2 where
  toFun c := ⟨cubicPartition c,
    ⟨c.val.1,(cubic_children S _ _ c.property).1⟩,
    ⟨c.val.2,(cubic_children S _ _ c.property).2.1⟩⟩
  invFun x := ⟨(x.2.1.val,x.2.2.val),
    cubic_assemble S _ _ x.2.1 x.2.2 x.1.property.2.2.1
      x.1.property.2.2.2.1 x.1.property.2.2.2.2⟩
  left_inv := by intro c; rfl
  right_inv := by
    rintro ⟨⟨⟨A,B⟩,hP⟩,⟨t,ht⟩,⟨u,hu⟩⟩
    have ht' := ((mem_diagrams _ _).mp ht).2.2
    have hu' := ((mem_diagrams _ _).mp hu).2.2
    dsimp at ht' hu'
    subst A
    subst B
    rfl

theorem quartic_children {n : ℕ} (S : Finset (Fin n)) (t u v : Tree n)
    (h : Tree.quartic t u v ∈ diagrams S) :
    t ∈ diagrams t.leaves.toFinset ∧ u ∈ diagrams u.leaves.toFinset ∧
    v ∈ diagrams v.leaves.toFinset ∧
    Disjoint t.leaves.toFinset u.leaves.toFinset ∧
    Disjoint (t.leaves.toFinset ∪ u.leaves.toFinset) v.leaves.toFinset ∧
    (t.leaves.toFinset ∪ u.leaves.toFinset) ∪ v.leaves.toFinset = S ∧
    t.minimum < u.minimum ∧ u.minimum < v.minimum := by
  rw [mem_diagrams] at h
  have hn := List.nodup_append'.mp h.2.1
  have hn' := List.nodup_append'.mp hn.1
  exact ⟨(mem_diagrams _ _).mpr ⟨h.1.1,hn'.1,rfl⟩,
    (mem_diagrams _ _).mpr ⟨h.1.2.1,hn'.2.1,rfl⟩,
    (mem_diagrams _ _).mpr ⟨h.1.2.2.1,hn.2.1,rfl⟩,
    (list_disjoint_iff _ _).mp hn'.2.2,
    by simpa only [List.toFinset_append] using (list_disjoint_iff _ _).mp hn.2.2,
    by simpa only [Tree.leaves, List.toFinset_append] using h.2.2,
    h.1.2.2.2.1,h.1.2.2.2.2⟩

abbrev TernaryPartition {n : ℕ} (S : Finset (Fin n)) :=
  {P : (Finset (Fin n) × Finset (Fin n)) × Finset (Fin n) //
    P.1.1.Nonempty ∧ P.1.2.Nonempty ∧ P.2.Nonempty ∧
    Disjoint P.1.1 P.1.2 ∧ Disjoint (P.1.1 ∪ P.1.2) P.2 ∧
    (P.1.1 ∪ P.1.2) ∪ P.2 = S ∧
    minimumLabel P.1.1 < minimumLabel P.1.2 ∧ minimumLabel P.1.2 < minimumLabel P.2}

theorem quartic_assemble {n : ℕ} (S A B C : Finset (Fin n))
    (t : Diagram A) (u : Diagram B) (v : Diagram C)
    (hd : Disjoint A B) (hd' : Disjoint (A ∪ B) C) (hu : (A ∪ B) ∪ C = S)
    (ho : minimumLabel A < minimumLabel B) (ho' : minimumLabel B < minimumLabel C) :
    Tree.quartic t u v ∈ diagrams S := by
  have ht := (mem_diagrams A t).mp t.property
  have hv := (mem_diagrams B u).mp u.property
  have hw := (mem_diagrams C v).mp v.property
  have ht' := ht.2.2
  have hv' := hv.2.2
  have hw' := hw.2.2
  apply (mem_diagrams _ _).mpr
  refine ⟨⟨ht.1,hv.1,hw.1,?_,?_⟩,?_,?_⟩
  · rw [← ht', ← hv', tree_minimum, tree_minimum] at ho
    exact_mod_cast ho
  · rw [← hv', ← hw', tree_minimum, tree_minimum] at ho'
    exact_mod_cast ho'
  · apply List.nodup_append'.mpr
    refine ⟨?_,hw.2.1,?_⟩
    · exact List.nodup_append'.mpr ⟨ht.2.1,hv.2.1,
        (list_disjoint_iff _ _).mpr (by simpa [ht',hv'] using hd)⟩
    · apply (list_disjoint_iff _ _).mpr
      simpa only [List.toFinset_append,ht',hv',hw'] using hd'
  · simpa only [Tree.leaves,List.toFinset_append,ht',hv',hw'] using hu

def quarticPartition {n : ℕ} {S : Finset (Fin n)} (c : QuarticCut S) : TernaryPartition S :=
  ⟨((c.val.1.1.leaves.toFinset,c.val.1.2.leaves.toFinset),c.val.2.leaves.toFinset),
    tree_leafset_nonempty c.val.1.1,tree_leafset_nonempty c.val.1.2,tree_leafset_nonempty c.val.2,
    (quartic_children S _ _ _ c.property).2.2.2.1,
    (quartic_children S _ _ _ c.property).2.2.2.2.1,
    (quartic_children S _ _ _ c.property).2.2.2.2.2.1,
    by rw [tree_minimum,tree_minimum]; exact_mod_cast (quartic_children S _ _ _ c.property).2.2.2.2.2.2.1,
    by rw [tree_minimum,tree_minimum]; exact_mod_cast (quartic_children S _ _ _ c.property).2.2.2.2.2.2.2⟩

def quarticPartitionEquiv {n : ℕ} (S : Finset (Fin n)) :
    QuarticCut S ≃ Σ P : TernaryPartition S,
      (Diagram P.val.1.1 × Diagram P.val.1.2) × Diagram P.val.2 where
  toFun c := ⟨quarticPartition c,
    (⟨c.val.1.1,(quartic_children S _ _ _ c.property).1⟩,
      ⟨c.val.1.2,(quartic_children S _ _ _ c.property).2.1⟩),
    ⟨c.val.2,(quartic_children S _ _ _ c.property).2.2.1⟩⟩
  invFun x := ⟨((x.2.1.1.val,x.2.1.2.val),x.2.2.val),
    quartic_assemble S _ _ _ x.2.1.1 x.2.1.2 x.2.2
      x.1.property.2.2.2.1 x.1.property.2.2.2.2.1 x.1.property.2.2.2.2.2.1
      x.1.property.2.2.2.2.2.2.1 x.1.property.2.2.2.2.2.2.2⟩
  left_inv := by intro c; rfl
  right_inv := by
    rintro ⟨⟨⟨⟨A,B⟩,C⟩,hP⟩,⟨⟨t,ht⟩,⟨u,hu⟩⟩,⟨v,hv⟩⟩
    have ht' := ((mem_diagrams _ _).mp ht).2.2
    have hu' := ((mem_diagrams _ _).mp hu).2.2
    have hv' := ((mem_diagrams _ _).mp hv).2.2
    dsimp at ht' hu' hv'
    subst A
    subst B
    subst C
    rfl

/-- An exact partition regrouping for every additive diagram weight. -/
theorem sum_diagrams_rootCuts {n : ℕ} {V : Type*} [AddCommMonoid V]
    (S : Finset (Fin n)) (F : Tree n → V) :
    (∑ t ∈ diagrams S, F t) =
      (∑ i : LeafCut S, F (.leaf i.val)) +
      (∑ c : CubicCut S, F (.cubic c.val.1 c.val.2)) +
      (∑ c : QuarticCut S, F (.quartic c.val.1.1 c.val.1.2 c.val.2)) := by
  rw [← Finset.sum_coe_sort]
  rw [← (rootCutEquiv S).symm.sum_comp (fun t : Diagram S => F t.val)]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [rootCutEquiv, Equiv.coe_fn_symm_mk]
  exact (add_assoc _ _ _).symm

theorem sum_cubicCuts_partitions {n : ℕ} {V : Type*} [AddCommMonoid V]
    (S : Finset (Fin n)) (F : Tree n → Tree n → V) :
    (∑ c : CubicCut S, F c.val.1 c.val.2) =
      ∑ P : BinaryPartition S, ∑ t : Diagram P.val.1, ∑ u : Diagram P.val.2, F t.val u.val := by
  rw [← (cubicPartitionEquiv S).symm.sum_comp (fun c : CubicCut S => F c.val.1 c.val.2)]
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro P _
  rw [Fintype.sum_prod_type]
  rfl

theorem sum_quarticCuts_partitions {n : ℕ} {V : Type*} [AddCommMonoid V]
    (S : Finset (Fin n)) (F : Tree n → Tree n → Tree n → V) :
    (∑ c : QuarticCut S, F c.val.1.1 c.val.1.2 c.val.2) =
      ∑ P : TernaryPartition S, ∑ t : Diagram P.val.1.1, ∑ u : Diagram P.val.1.2,
        ∑ v : Diagram P.val.2, F t.val u.val v.val := by
  rw [← (quarticPartitionEquiv S).symm.sum_comp
    (fun c : QuarticCut S => F c.val.1.1 c.val.1.2 c.val.2)]
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro P _
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  rfl

/-- Full canonical binary/ternary partition recursion for arbitrary diagram weights. -/
theorem sum_diagrams_partitions {n : ℕ} {V : Type*} [AddCommMonoid V]
    (S : Finset (Fin n)) (F : Tree n → V) :
    (∑ t ∈ diagrams S, F t) =
      (∑ i : LeafCut S, F (.leaf i.val)) +
      (∑ P : BinaryPartition S, ∑ t : Diagram P.val.1, ∑ u : Diagram P.val.2,
        F (.cubic t.val u.val)) +
      (∑ P : TernaryPartition S, ∑ t : Diagram P.val.1.1, ∑ u : Diagram P.val.1.2,
        ∑ v : Diagram P.val.2, F (.quartic t.val u.val v.val)) := by
  rw [sum_diagrams_rootCuts,
    sum_cubicCuts_partitions S (fun t u => F (.cubic t u)),
    sum_quarticCuts_partitions S (fun t u v => F (.quartic t u v))]

def subsetMomentum {n : ℕ} (p : Fin n → R4) (S : Finset (Fin n)) : R4 :=
  ∑ i ∈ S, p i

theorem diagram_momentum {n : ℕ} (p : Fin n → R4) {S : Finset (Fin n)} (t : Diagram S) :
    t.val.momentum p = subsetMomentum p S := by
  have h := (mem_diagrams S t.val).mp t.property
  rw [tree_momentum_sum, ← List.sum_toFinset p h.2.1, h.2.2]
  rfl

theorem binary_card_lt {n : ℕ} {S : Finset (Fin n)} (P : BinaryPartition S) :
    P.val.1.card < S.card ∧ P.val.2.card < S.card := by
  have h := Finset.card_union_of_disjoint P.property.2.2.1
  rw [P.property.2.2.2.1] at h
  have hA := Finset.card_pos.mpr P.property.1
  have hB := Finset.card_pos.mpr P.property.2.1
  omega

theorem ternary_card_lt {n : ℕ} {S : Finset (Fin n)} (P : TernaryPartition S) :
    P.val.1.1.card < S.card ∧ P.val.1.2.card < S.card ∧ P.val.2.card < S.card := by
  have h := Finset.card_union_of_disjoint P.property.2.2.2.1
  have h' := Finset.card_union_of_disjoint P.property.2.2.2.2.1
  rw [P.property.2.2.2.2.2.1] at h'
  have hA := Finset.card_pos.mpr P.property.1
  have hB := Finset.card_pos.mpr P.property.2.1
  have hC := Finset.card_pos.mpr P.property.2.2.1
  omega

/-- The actual amputated current has the canonical finite partition expansion.
Every child is a diagram of a strictly smaller leaf set; its momentum is the
sum of exactly that set's external momenta. -/
theorem amputatedCurrent_partitions {n : ℕ} (p ε : Fin n → R4)
    (c : Fin n → ColorIndex) (S : Finset (Fin n)) :
    amputatedCurrent p ε c S =
      (∑ i : LeafCut S, (Tree.leaf i.val).amputated p ε c) +
      (∑ P : BinaryPartition S, ∑ t : Diagram P.val.1, ∑ u : Diagram P.val.2,
        joinTwo (subsetMomentum p P.val.1) (subsetMomentum p P.val.2)
          (t.val.current p ε c) (u.val.current p ε c)) +
      (∑ P : TernaryPartition S, ∑ t : Diagram P.val.1.1, ∑ u : Diagram P.val.1.2,
        ∑ v : Diagram P.val.2,
        joinThree (t.val.current p ε c) (u.val.current p ε c) (v.val.current p ε c)) := by
  unfold amputatedCurrent
  rw [sum_diagrams_partitions]
  simp only [Tree.amputated, diagram_momentum]

#print axioms amputatedCurrent_partitions
#print axioms binary_card_lt
#print axioms ternary_card_lt
#print axioms quarticPartitionEquiv
#print axioms sum_diagrams_partitions
#print axioms cubic_children
#print axioms rootCutEquiv
#print axioms cubicPartitionEquiv
end Color.TreePartitions
