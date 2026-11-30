import GluonHardness.TreePartitionRefinement
import GluonHardness.TreeWard

/-! Canonical attachment tools for rerooting the actual labelled tree sum.
No root-independence assumption is made in this module. -/
noncomputable section
namespace Color.TreeRerooting
open TreeAmplitudeModel TreePartitions FourGluonSeed

/-- Attach two branches in their unique increasing-minimum order. -/
def attachTwo {n : ℕ} (t u : Tree n) : Tree n :=
  if t.minimum < u.minimum then .cubic t u else .cubic u t

/-- Attach three branches in increasing-minimum order. -/
def attachThree {n : ℕ} (t u v : Tree n) : Tree n :=
  if t.minimum < u.minimum then
    if u.minimum < v.minimum then .quartic t u v
    else if t.minimum < v.minimum then .quartic t v u else .quartic v t u
  else
    if t.minimum < v.minimum then .quartic u t v
    else if u.minimum < v.minimum then .quartic u v t else .quartic v u t

theorem minima_ne {n : ℕ} (t u : Tree n)
    (hd : Disjoint t.leaves.toFinset u.leaves.toFinset) : t.minimum ≠ u.minimum := by
  have h := TreePartitionRefinement.minimumLabel_ne
    (tree_leafset_nonempty t) (tree_leafset_nonempty u) hd
  rw [tree_minimum, tree_minimum] at h
  exact fun he => h (congrArg (fun k : ℕ => (k : WithTop ℕ)) he)

theorem attachTwo_eq {n : ℕ} (t u : Tree n) (h : t.minimum < u.minimum) :
    attachTwo t u = .cubic t u := by simp [attachTwo, h]

theorem attachThree_eq {n : ℕ} (t u v : Tree n)
    (h : t.minimum < u.minimum) (h' : u.minimum < v.minimum) :
    attachThree t u v = .quartic t u v := by simp [attachThree, h, h']

theorem attachTwo_comm {n : ℕ} (t u : Tree n) (h : t.minimum ≠ u.minimum) :
    attachTwo t u = attachTwo u t := by
  unfold attachTwo
  split_ifs <;> first | rfl | omega

theorem attachThree_swap_first {n : ℕ} (t u v : Tree n)
    (htu : t.minimum ≠ u.minimum) (htv : t.minimum ≠ v.minimum)
    (huv : u.minimum ≠ v.minimum) : attachThree t u v = attachThree u t v := by
  unfold attachThree
  split_ifs <;> first | rfl | omega

theorem attachThree_swap_last {n : ℕ} (t u v : Tree n)
    (_htu : t.minimum ≠ u.minimum) (_htv : t.minimum ≠ v.minimum)
    (huv : u.minimum ≠ v.minimum) : attachThree t u v = attachThree t v u := by
  unfold attachThree
  split_ifs <;> first | rfl | omega

theorem attachTwo_canonical {n : ℕ} (t u : Tree n) (ht : t.Canonical)
    (hu : u.Canonical) (hd : Disjoint t.leaves.toFinset u.leaves.toFinset) :
    (attachTwo t u).Canonical := by
  have h := minima_ne t u hd
  unfold attachTwo
  split_ifs <;> simp only [Tree.Canonical] <;> exact ⟨by assumption, by assumption, by omega⟩

theorem attachThree_canonical {n : ℕ} (t u v : Tree n)
    (ht : t.Canonical) (hu : u.Canonical) (hv : v.Canonical)
    (htu : Disjoint t.leaves.toFinset u.leaves.toFinset)
    (htv : Disjoint t.leaves.toFinset v.leaves.toFinset)
    (huv : Disjoint u.leaves.toFinset v.leaves.toFinset) :
    (attachThree t u v).Canonical := by
  have h1 := minima_ne t u htu
  have h2 := minima_ne t v htv
  have h3 := minima_ne u v huv
  unfold attachThree
  split_ifs <;> simp only [Tree.Canonical] <;>
    exact ⟨by assumption, by assumption, by assumption, by omega, by omega⟩

theorem attachTwo_leafset {n : ℕ} (t u : Tree n) :
    (attachTwo t u).leaves.toFinset = t.leaves.toFinset ∪ u.leaves.toFinset := by
  unfold attachTwo
  split_ifs <;> simp [Tree.leaves, Finset.union_comm]

theorem attachThree_leafset {n : ℕ} (t u v : Tree n) :
    (attachThree t u v).leaves.toFinset =
      t.leaves.toFinset ∪ u.leaves.toFinset ∪ v.leaves.toFinset := by
  unfold attachThree
  split_ifs <;> simp [Tree.leaves, Finset.union_comm, Finset.union_left_comm, Finset.union_assoc]

theorem attachTwo_momentum {n : ℕ} (p : Fin n → R4) (t u : Tree n) :
    (attachTwo t u).momentum p = t.momentum p + u.momentum p := by
  unfold attachTwo
  split_ifs <;> simp [Tree.momentum, add_comm]

theorem attachThree_momentum {n : ℕ} (p : Fin n → R4) (t u v : Tree n) :
    (attachThree t u v).momentum p = t.momentum p + u.momentum p + v.momentum p := by
  unfold attachThree
  split_ifs <;> simp [Tree.momentum, add_comm, add_left_comm]

theorem attachTwo_current {n : ℕ} (p ε : Fin n → R4) (c : Fin n → ColorIndex)
    (t u : Tree n) : (attachTwo t u).current p ε c = (Tree.cubic t u).current p ε c := by
  unfold attachTwo
  split_ifs
  · rfl
  · simp only [Tree.current, add_comm (u.momentum p), joinTwo_swap (u.momentum p)]

theorem attachThree_current {n : ℕ} (p ε : Fin n → R4) (c : Fin n → ColorIndex)
    (t u v : Tree n) :
    (attachThree t u v).current p ε c = (Tree.quartic t u v).current p ε c := by
  unfold attachThree
  split_ifs <;> simp only [Tree.current, add_comm, add_left_comm,
    joinThree_swap_first, joinThree_swap_last]

/-- Siblings of one vertex on a distinguished leaf-to-root path. -/
inductive Frame (n : ℕ) where
  | one : Tree n → Frame n
  | two : Tree n → Tree n → Frame n
  deriving DecidableEq

def Frame.attach {n : ℕ} : Frame n → Tree n → Tree n
  | .one u, t => attachTwo t u
  | .two u v, t => attachThree t u v

def Frame.leafset {n : ℕ} : Frame n → Finset (Fin n)
  | .one u => u.leaves.toFinset
  | .two u v => u.leaves.toFinset ∪ v.leaves.toFinset

def Frame.Ordered {n : ℕ} : Frame n → Prop
  | .one _ => True
  | .two u v => u.minimum < v.minimum

/-- The frames are listed from the distinguished leaf outwards. -/
def spine {n : ℕ} (i : Fin n) : Tree n → List (Frame n)
  | .leaf _ => []
  | .cubic t u =>
      if i ∈ t.leaves then spine i t ++ [.one u] else spine i u ++ [.one t]
  | .quartic t u v =>
      if i ∈ t.leaves then spine i t ++ [.two u v]
      else if i ∈ u.leaves then spine i u ++ [.two t v]
      else spine i v ++ [.two t u]

def plug {n : ℕ} : Tree n → List (Frame n) → Tree n
  | t, [] => t
  | t, f :: fs => plug (f.attach t) fs

theorem plug_append {n : ℕ} (t : Tree n) (fs gs : List (Frame n)) :
    plug t (fs ++ gs) = plug (plug t fs) gs := by
  induction fs generalizing t with
  | nil => rfl
  | cons f fs ih => exact ih (f.attach t)

theorem spine_attach {n : ℕ} (i : Fin n) (f : Frame n) (t : Tree n)
    (hi : i ∈ t.leaves) (hf : i ∉ f.leafset) (ho : f.Ordered) :
    spine i (f.attach t) = spine i t ++ [f] := by
  cases f with
  | one u =>
    have hu : i ∉ u.leaves := by simpa [Frame.leafset] using hf
    simp only [Frame.attach, attachTwo]
    split_ifs <;> simp [spine, hi, hu]
  | two u v =>
    have hu : i ∉ u.leaves := by simpa [Frame.leafset] using (show i ∉ u.leaves.toFinset from fun h => hf (Finset.mem_union_left _ h))
    have hv : i ∉ v.leaves := by simpa [Frame.leafset] using (show i ∉ v.leaves.toFinset from fun h => hf (Finset.mem_union_right _ h))
    have huv : u.minimum < v.minimum := ho
    simp only [Frame.attach, attachThree]
    split_ifs <;> simp_all [spine]

theorem spine_plug {n : ℕ} (i : Fin n) (t : Tree n) (fs : List (Frame n))
    (hi : i ∈ t.leaves) (hf : ∀ f ∈ fs, i ∉ f.leafset ∧ f.Ordered) :
    spine i (plug t fs) = spine i t ++ fs := by
  induction fs generalizing t with
  | nil => simp [plug]
  | cons f fs ih =>
    have hfi := hf f (by simp)
    have hmem : i ∈ (f.attach t).leaves := by
      have hit : i ∈ t.leaves.toFinset := List.mem_toFinset.mpr hi
      cases f with
      | one u => simpa only [Frame.attach, ← List.mem_toFinset, attachTwo_leafset] using Finset.mem_union_left u.leaves.toFinset hit
      | two u v => simpa only [Frame.attach, ← List.mem_toFinset, attachThree_leafset] using Finset.mem_union_left v.leaves.toFinset (Finset.mem_union_left u.leaves.toFinset hit)
    rw [plug, ih (f.attach t) hmem (fun g hg => hf g (by simp [hg])),
      spine_attach i f t hi hfi.1 hfi.2]
    simp

theorem plug_spine {n : ℕ} (i : Fin n) (t : Tree n)
    (hc : t.Canonical) (hi : i ∈ t.leaves) : plug (.leaf i) (spine i t) = t := by
  induction t with
  | leaf j =>
    have hij : i = j := by simpa [Tree.leaves] using hi
    subst j
    rfl
  | cubic t u iht ihu =>
    rcases hc with ⟨ht, hu, htu⟩
    by_cases hit : i ∈ t.leaves
    · simp only [spine, if_pos hit, plug_append, plug, Frame.attach, iht ht hit]
      exact attachTwo_eq t u htu
    · have hiu : i ∈ u.leaves := by simpa [Tree.leaves, hit] using hi
      simp only [spine, if_neg hit, plug_append, plug, Frame.attach, ihu hu hiu]
      simp [attachTwo, not_lt_of_gt htu]
  | quartic t u v iht ihu ihv =>
    rcases hc with ⟨ht,hu,hv,htu,huv⟩
    by_cases hit : i ∈ t.leaves
    · simp only [spine, if_pos hit, plug_append, plug, Frame.attach, iht ht hit]
      exact attachThree_eq t u v htu huv
    · by_cases hiu : i ∈ u.leaves
      · simp only [spine, if_neg hit, if_pos hiu, plug_append, plug, Frame.attach, ihu hu hiu]
        simp [attachThree, not_lt_of_gt htu, huv]
      · have hiv : i ∈ v.leaves := by simpa [Tree.leaves, hit, hiu] using hi
        simp only [spine, if_neg hit, if_neg hiu, plug_append, plug, Frame.attach, ihv hv hiv]
        simp [attachThree, not_lt_of_gt (lt_trans htu huv), not_lt_of_gt huv, htu]

theorem forall_append_singleton {α : Type*} {P : α → Prop} {l : List α} {a : α}
    (hl : ∀ x ∈ l, P x) (ha : P a) : ∀ x ∈ l ++ [a], P x := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact hl x hx
  · simpa only [List.mem_singleton.mp hx] using ha

theorem spine_ordered {n : ℕ} (i : Fin n) (t : Tree n) (hc : t.Canonical) :
    ∀ f ∈ spine i t, f.Ordered := by
  induction t with
  | leaf j => simp [spine]
  | cubic t u iht ihu =>
    rcases hc with ⟨ht,hu,htu⟩
    simp only [spine]
    split_ifs
    · exact forall_append_singleton (iht ht) trivial
    · exact forall_append_singleton (ihu hu) trivial
  | quartic t u v iht ihu ihv =>
    rcases hc with ⟨ht,hu,hv,htu,huv⟩
    simp only [spine]
    split_ifs
    · exact forall_append_singleton (iht ht) huv
    · exact forall_append_singleton (ihu hu) (lt_trans htu huv)
    · exact forall_append_singleton (ihv hv) htu

theorem spine_fresh {n : ℕ} (i j : Fin n) (t : Tree n) (hi : i ∉ t.leaves) :
    ∀ f ∈ spine j t, i ∉ f.leafset := by
  induction t with
  | leaf k => simp [spine]
  | cubic t u iht ihu =>
    have ht : i ∉ t.leaves := fun h => hi (by simp [Tree.leaves, h])
    have hu : i ∉ u.leaves := fun h => hi (by simp [Tree.leaves, h])
    simp only [spine]
    split_ifs
    · exact forall_append_singleton (iht ht) (by simpa [Frame.leafset] using hu)
    · exact forall_append_singleton (ihu hu) (by simpa [Frame.leafset] using ht)
  | quartic t u v iht ihu ihv =>
    have ht : i ∉ t.leaves := fun h => hi (by simp [Tree.leaves, h])
    have hu : i ∉ u.leaves := fun h => hi (by simp [Tree.leaves, h])
    have hv : i ∉ v.leaves := fun h => hi (by simp [Tree.leaves, h])
    simp only [spine]
    split_ifs
    · exact forall_append_singleton (iht ht) (by simp [Frame.leafset, hu, hv])
    · exact forall_append_singleton (ihu hu) (by simp [Frame.leafset, ht, hv])
    · exact forall_append_singleton (ihv hv) (by simp [Frame.leafset, ht, hu])

/-- Move the distinguished external root from `i` to the leaf `j`. -/
def reroot {n : ℕ} (i j : Fin n) (t : Tree n) : Tree n :=
  plug (.leaf i) (spine j t).reverse

theorem spine_reroot {n : ℕ} (i j : Fin n) (t : Tree n)
    (hc : t.Canonical) (hi : i ∉ t.leaves) :
    spine i (reroot i j t) = (spine j t).reverse := by
  unfold reroot
  rw [spine_plug i (.leaf i) _ (by simp [Tree.leaves])]
  · rfl
  · intro f hf
    have hf' := List.mem_reverse.mp hf
    exact ⟨spine_fresh i j t hi f hf', spine_ordered j t hc f hf'⟩

theorem reroot_involutive {n : ℕ} (i j : Fin n) (t : Tree n)
    (hc : t.Canonical) (hi : i ∉ t.leaves) (hj : j ∈ t.leaves) :
    reroot j i (reroot i j t) = t := by
  change plug (.leaf j) (spine i (reroot i j t)).reverse = t
  rw [spine_reroot i j t hc hi, List.reverse_reverse]
  exact plug_spine j t hc hj

def Frame.leaves {n : ℕ} : Frame n → List (Fin n)
  | .one u => u.leaves
  | .two u v => u.leaves ++ v.leaves

def Frame.Canonical {n : ℕ} : Frame n → Prop
  | .one u => u.Canonical
  | .two u v => u.Canonical ∧ v.Canonical ∧ u.minimum < v.minimum

theorem Frame.attach_leaves_perm {n : ℕ} (f : Frame n) (t : Tree n) :
    (f.attach t).leaves.Perm (t.leaves ++ f.leaves) := by
  cases f with
  | one u =>
    simp only [Frame.attach, attachTwo, Frame.leaves]
    split_ifs
    · exact List.Perm.refl _
    · exact List.perm_append_comm
  | two u v =>
    simp only [Frame.attach, attachThree, Frame.leaves]
    split_ifs <;> apply List.perm_iff_count.mpr <;> intro a <;>
      simp [Tree.leaves, List.count_append, add_comm, add_left_comm, add_assoc]

theorem plug_leaves_perm {n : ℕ} (t : Tree n) (fs : List (Frame n)) :
    (plug t fs).leaves.Perm (t.leaves ++ fs.flatMap Frame.leaves) := by
  induction fs generalizing t with
  | nil => simp [plug]
  | cons f fs ih =>
    have hp := (f.attach_leaves_perm t).append_right (fs.flatMap Frame.leaves)
    exact (ih (f.attach t)).trans (by simpa [List.flatMap_cons, List.append_assoc] using hp)

theorem Frame.attach_canonical {n : ℕ} (f : Frame n) (t : Tree n)
    (ht : t.Canonical) (hf : f.Canonical) (hn : (t.leaves ++ f.leaves).Nodup) :
    (f.attach t).Canonical := by
  cases f with
  | one u =>
    apply attachTwo_canonical t u ht hf
    exact (list_disjoint_iff _ _).mp (List.nodup_append'.mp hn).2.2
  | two u v =>
    have h := List.nodup_append'.mp hn
    have h' := List.nodup_append'.mp h.2.1
    have htu : Disjoint t.leaves.toFinset u.leaves.toFinset := by
      apply Finset.disjoint_left.mpr
      intro i hi hj
      exact h.2.2 (List.mem_toFinset.mp hi) (List.mem_append_left _ (List.mem_toFinset.mp hj))
    have htv : Disjoint t.leaves.toFinset v.leaves.toFinset := by
      apply Finset.disjoint_left.mpr
      intro i hi hj
      exact h.2.2 (List.mem_toFinset.mp hi) (List.mem_append_right _ (List.mem_toFinset.mp hj))
    exact attachThree_canonical t u v ht hf.1 hf.2.1 htu htv
      ((list_disjoint_iff _ _).mp h'.2.2)

theorem plug_canonical {n : ℕ} (t : Tree n) (fs : List (Frame n))
    (ht : t.Canonical) (hf : ∀ f ∈ fs, f.Canonical)
    (hn : (t.leaves ++ fs.flatMap Frame.leaves).Nodup) : (plug t fs).Canonical := by
  induction fs generalizing t with
  | nil => exact ht
  | cons f fs ih =>
    have hn' : ((t.leaves ++ f.leaves) ++ fs.flatMap Frame.leaves).Nodup := by
      simpa [List.flatMap_cons, List.append_assoc] using hn
    have hnt : (t.leaves ++ f.leaves).Nodup := (List.nodup_append'.mp hn').1
    have hna : ((f.attach t).leaves ++ fs.flatMap Frame.leaves).Nodup :=
      ((f.attach_leaves_perm t).append_right _).nodup_iff.mpr hn'
    exact ih (f.attach t) (f.attach_canonical t ht (hf f (by simp)) hnt)
      (fun g hg => hf g (by simp [hg])) hna

theorem spine_canonical {n : ℕ} (i : Fin n) (t : Tree n) (hc : t.Canonical) :
    ∀ f ∈ spine i t, f.Canonical := by
  induction t with
  | leaf j => simp [spine]
  | cubic t u iht ihu =>
    rcases hc with ⟨ht,hu,htu⟩
    simp only [spine]
    split_ifs
    · exact forall_append_singleton (iht ht) hu
    · exact forall_append_singleton (ihu hu) ht
  | quartic t u v iht ihu ihv =>
    rcases hc with ⟨ht,hu,hv,htu,huv⟩
    simp only [spine]
    split_ifs
    · exact forall_append_singleton (iht ht) ⟨hu,hv,huv⟩
    · exact forall_append_singleton (ihu hu) ⟨ht,hv,lt_trans htu huv⟩
    · exact forall_append_singleton (ihv hv) ⟨ht,hu,htu⟩

theorem reroot_good {n : ℕ} (i j : Fin n) (t : Tree n)
    (hc : t.Canonical) (hn : t.leaves.Nodup) (hi : i ∉ t.leaves) (hj : j ∈ t.leaves) :
    (reroot i j t).Canonical ∧ (reroot i j t).leaves.Nodup ∧
      (reroot i j t).leaves.toFinset = insert i (t.leaves.toFinset.erase j) := by
  let fs := spine j t
  have hp : t.leaves.Perm (j :: fs.flatMap Frame.leaves) := by
    have hp0 := plug_leaves_perm (.leaf j) fs
    rw [show plug (.leaf j) fs = t from plug_spine j t hc hj] at hp0
    simpa [Tree.leaves] using hp0
  have hn' := List.nodup_cons.mp (hp.nodup_iff.mp hn)
  have hifresh : i ∉ fs.flatMap Frame.leaves := by
    intro h
    exact hi (hp.mem_iff.mpr (List.mem_cons_of_mem _ h))
  have hrev : (fs.reverse.flatMap Frame.leaves).Perm (fs.flatMap Frame.leaves) :=
    (List.reverse_perm fs).flatMap_right Frame.leaves
  have hnrev : (i :: fs.reverse.flatMap Frame.leaves).Nodup :=
    List.nodup_cons.mpr ⟨fun h => hifresh (hrev.mem_iff.mp h), hrev.nodup_iff.mpr hn'.2⟩
  have hp' := plug_leaves_perm (.leaf i) fs.reverse
  have hnr : (reroot i j t).leaves.Nodup := hp'.nodup_iff.mpr hnrev
  refine ⟨plug_canonical (.leaf i) fs.reverse trivial ?_ hnrev, hnr, ?_⟩
  · intro f hf
    exact spine_canonical j t hc f (List.mem_reverse.mp hf)
  · have hs : t.leaves.toFinset = insert j (fs.flatMap Frame.leaves).toFinset := by
      simpa using List.toFinset_eq_of_perm _ _ hp
    have hsr : (reroot i j t).leaves.toFinset = insert i (fs.flatMap Frame.leaves).toFinset := by
      change (plug (.leaf i) fs.reverse).leaves.toFinset = _
      simpa [Tree.leaves, List.toFinset_eq_of_perm _ _ hrev] using List.toFinset_eq_of_perm _ _ hp'
    rw [hsr, hs, Finset.erase_insert (by simpa using hn'.1)]

def rerootEquiv {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    Diagram (Finset.univ.erase i) ≃ Diagram (Finset.univ.erase j) where
  toFun t := ⟨reroot i j t, by
    have ht := (mem_diagrams _ _).mp t.property
    have hi : i ∉ t.val.leaves := by rw [← List.mem_toFinset, ht.2.2]; simp
    have hj : j ∈ t.val.leaves := by rw [← List.mem_toFinset, ht.2.2]; simp [Ne.symm hij]
    have hg := reroot_good i j t ht.1 ht.2.1 hi hj
    apply (mem_diagrams _ _).mpr
    refine ⟨hg.1,hg.2.1,?_⟩
    rw [hg.2.2, ht.2.2]
    ext k
    simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_univ, and_true]
    by_cases hki : k = i <;> by_cases hkj : k = j <;> simp_all⟩
  invFun t := ⟨reroot j i t, by
    have ht := (mem_diagrams _ _).mp t.property
    have hj : j ∉ t.val.leaves := by rw [← List.mem_toFinset, ht.2.2]; simp
    have hi : i ∈ t.val.leaves := by rw [← List.mem_toFinset, ht.2.2]; simp [hij]
    have hg := reroot_good j i t ht.1 ht.2.1 hj hi
    apply (mem_diagrams _ _).mpr
    refine ⟨hg.1,hg.2.1,?_⟩
    rw [hg.2.2, ht.2.2]
    ext k
    simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_univ, and_true]
    by_cases hki : k = i <;> by_cases hkj : k = j <;> simp_all⟩
  left_inv t := by
    apply Subtype.ext
    have ht := (mem_diagrams _ _).mp t.property
    apply reroot_involutive i j t ht.1
    · rw [← List.mem_toFinset, ht.2.2]; simp
    · rw [← List.mem_toFinset, ht.2.2]; simp [Ne.symm hij]
  right_inv t := by
    apply Subtype.ext
    have ht := (mem_diagrams _ _).mp t.property
    apply reroot_involutive j i t ht.1
    · rw [← List.mem_toFinset, ht.2.2]; simp
    · rw [← List.mem_toFinset, ht.2.2]; simp [hij]

def supportedRerootEquiv {n : ℕ} (S : Finset (Fin n)) (i j : Fin n)
    (hiS : i ∈ S) (hjS : j ∈ S) (hij : i ≠ j) :
    Diagram (S.erase i) ≃ Diagram (S.erase j) where
  toFun t := ⟨reroot i j t, by
    have ht := (mem_diagrams _ _).mp t.property
    have hi : i ∉ t.val.leaves := by rw [← List.mem_toFinset, ht.2.2]; simp
    have hj : j ∈ t.val.leaves := by rw [← List.mem_toFinset, ht.2.2]; simp [Ne.symm hij, hjS]
    have hg := reroot_good i j t ht.1 ht.2.1 hi hj
    apply (mem_diagrams _ _).mpr
    refine ⟨hg.1,hg.2.1,?_⟩
    rw [hg.2.2, ht.2.2]
    ext k
    simp only [Finset.mem_insert, Finset.mem_erase]
    by_cases hki : k = i <;> by_cases hkj : k = j <;> simp_all⟩
  invFun t := ⟨reroot j i t, by
    have ht := (mem_diagrams _ _).mp t.property
    have hj : j ∉ t.val.leaves := by rw [← List.mem_toFinset, ht.2.2]; simp
    have hi : i ∈ t.val.leaves := by rw [← List.mem_toFinset, ht.2.2]; simp [hij, hiS]
    have hg := reroot_good j i t ht.1 ht.2.1 hj hi
    apply (mem_diagrams _ _).mpr
    refine ⟨hg.1,hg.2.1,?_⟩
    rw [hg.2.2, ht.2.2]
    ext k
    simp only [Finset.mem_insert, Finset.mem_erase]
    by_cases hki : k = i <;> by_cases hkj : k = j <;> simp_all⟩
  left_inv t := by
    apply Subtype.ext
    have ht := (mem_diagrams _ _).mp t.property
    apply reroot_involutive i j t ht.1
    · rw [← List.mem_toFinset, ht.2.2]; simp
    · rw [← List.mem_toFinset, ht.2.2]; simp [Ne.symm hij, hjS]
  right_inv t := by
    apply Subtype.ext
    have ht := (mem_diagrams _ _).mp t.property
    apply reroot_involutive j i t ht.1
    · rw [← List.mem_toFinset, ht.2.2]; simp
    · rw [← List.mem_toFinset, ht.2.2]; simp [hij, hiS]

#print axioms supportedRerootEquiv
#print axioms reroot_involutive
#print axioms reroot_good
#print axioms rerootEquiv
end Color.TreeRerooting
