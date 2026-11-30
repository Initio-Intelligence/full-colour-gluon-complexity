import GluonHardness.FourGluonSeed

/-! Explicit rooted color-dressed cubic/quartic tree diagrams, at g=1, in the
metric and Feynman-rule conventions of `FourGluonSeed`. The root is amputated.
No Ward or soft theorem is assumed. Reference: Duhr–Hoeche–Maltoni,
https://arxiv.org/abs/hep-ph/0607057, section 3. -/
noncomputable section
set_option maxRecDepth 10000
namespace Color.TreeAmplitudeModel
open FourGluonSeed
attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three
abbrev Current := ColorIndex → R4

theorem dot_comm (p q : R4) : dot p q = dot q p := by unfold dot; ring

theorem f_swap (a b c : ColorIndex) :
    structureConstant b a c = -structureConstant a b c := by
  unfold structureConstant
  rw [AdjointColor.real_G_cyclic b a c, AdjointColor.real_G_swap_last a b c]
  ring

/-- Colored cubic vertex, with its output Lorentz index raised. -/
def cubicVertex (a b c : ColorIndex) (p q B C : R4) : R4 :=
  structureConstant b c a • cubicCurrent p q (-(p+q)) B C

theorem cubicVertex_swap (a b c : ColorIndex) (p q B C : R4) :
    cubicVertex a c b q p C B = cubicVertex a b c p q B C := by
  funext μ
  unfold cubicVertex
  rw [f_swap c b a]
  simp only [cubicCurrent, Pi.smul_apply, smul_eq_mul,
    Pi.add_apply, Pi.sub_apply, Pi.neg_apply, dot]
  ring

/-- Full quartic vertex, containing all three color structures. -/
def quarticVertex (a b c d : ColorIndex) (B C D : R4) : R4 := fun μ =>
  ∑ e : ColorIndex,
    (structureConstant a b e * structureConstant c d e *
      (C μ * dot B D - D μ * dot B C) +
    structureConstant a c e * structureConstant b d e *
      (B μ * dot C D - D μ * dot B C) +
    structureConstant a d e * structureConstant b c e *
      (B μ * dot C D - C μ * dot B D))

theorem quarticVertex_swap_first (a b c d : ColorIndex) (B C D : R4) :
    quarticVertex a c b d C B D = quarticVertex a b c d B C D := by
  funext μ
  apply Finset.sum_congr rfl
  intro e _
  rw [f_swap c b e, dot_comm C B]
  ring

theorem quarticVertex_swap_last (a b c d : ColorIndex) (B C D : R4) :
    quarticVertex a b d c B D C = quarticVertex a b c d B C D := by
  funext μ
  apply Finset.sum_congr rfl
  intro e _
  rw [f_swap d c e, dot_comm D C]
  ring

def joinTwo (p q : R4) (B C : Current) : Current := fun a =>
  ∑ b : ColorIndex, ∑ c : ColorIndex, cubicVertex a b c p q (B b) (C c)

def joinThree (B C D : Current) : Current := fun a =>
  ∑ b : ColorIndex, ∑ c : ColorIndex, ∑ d : ColorIndex,
    quarticVertex a b c d (B b) (C c) (D d)

theorem joinTwo_swap (p q : R4) (B C : Current) :
    joinTwo q p C B = joinTwo p q B C := by
  funext a
  unfold joinTwo
  rw [Finset.sum_comm]
  simp_rw [cubicVertex_swap]

theorem joinThree_swap_first (B C D : Current) :
    joinThree C B D = joinThree B C D := by
  funext a
  unfold joinThree
  rw [Finset.sum_comm]
  simp_rw [quarticVertex_swap_first]

theorem joinThree_swap_last (B C D : Current) :
    joinThree B D C = joinThree B C D := by
  funext a
  unfold joinThree
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_comm]
  simp_rw [quarticVertex_swap_last]

inductive Tree (n : ℕ) where
  | leaf : Fin n → Tree n
  | cubic : Tree n → Tree n → Tree n
  | quartic : Tree n → Tree n → Tree n → Tree n
  deriving DecidableEq

def Tree.leaves {n : ℕ} : Tree n → List (Fin n)
  | .leaf i => [i]
  | .cubic t u => t.leaves ++ u.leaves
  | .quartic t u v => t.leaves ++ u.leaves ++ v.leaves

def Tree.minimum {n : ℕ} : Tree n → ℕ
  | .leaf i => i.val
  | .cubic t u => min t.minimum u.minimum
  | .quartic t u v => min (min t.minimum u.minimum) v.minimum

/-- Increasing minima choose one ordering of disjoint leaf-labelled children. -/
def Tree.Canonical {n : ℕ} : Tree n → Prop
  | .leaf _ => True
  | .cubic t u => t.Canonical ∧ u.Canonical ∧ t.minimum < u.minimum
  | .quartic t u v => t.Canonical ∧ u.Canonical ∧ v.Canonical ∧
      t.minimum < u.minimum ∧ u.minimum < v.minimum

instance {n : ℕ} (t : Tree n) : Decidable t.Canonical := by
  induction t with
  | leaf i => exact isTrue trivial
  | cubic t u ht hu => unfold Tree.Canonical; infer_instance
  | quartic t u v ht hu hv => unfold Tree.Canonical; infer_instance

def Tree.height {n : ℕ} : Tree n → ℕ
  | .leaf _ => 0
  | .cubic t u => max t.height u.height + 1
  | .quartic t u v => max (max t.height u.height) v.height + 1

theorem Tree.leaves_nonempty {n : ℕ} (t : Tree n) : 0 < t.leaves.length := by
  induction t with
  | leaf i => simp [Tree.leaves]
  | cubic t u ht hu => simp only [Tree.leaves, List.length_append]; omega
  | quartic t u v ht hu hv => simp only [Tree.leaves, List.length_append]; omega

theorem Tree.height_lt_leaves {n : ℕ} (t : Tree n) : t.height < t.leaves.length := by
  induction t with
  | leaf i => simp [Tree.height, Tree.leaves]
  | cubic t u ht hu =>
      have := t.leaves_nonempty
      have := u.leaves_nonempty
      simp only [Tree.height, Tree.leaves, List.length_append]
      omega
  | quartic t u v ht hu hv =>
      have := t.leaves_nonempty
      have := u.leaves_nonempty
      have := v.leaves_nonempty
      simp only [Tree.height, Tree.leaves, List.length_append]
      omega

def Tree.momentum {n : ℕ} (p : Fin n → R4) : Tree n → R4
  | .leaf i => p i
  | .cubic t u => t.momentum p + u.momentum p
  | .quartic t u v => t.momentum p + u.momentum p + v.momentum p

/-- Real stripped current; every nonleaf root edge carries a propagator. -/
def Tree.current {n : ℕ} (p ε : Fin n → R4) (c : Fin n → ColorIndex) : Tree n → Current
  | .leaf i => fun a => if a = c i then ε i else 0
  | .cubic t u =>
      (dot (t.momentum p + u.momentum p) (t.momentum p + u.momentum p))⁻¹ •
        joinTwo (t.momentum p) (u.momentum p) (t.current p ε c) (u.current p ε c)
  | .quartic t u v =>
      (dot (t.momentum p + u.momentum p + v.momentum p)
        (t.momentum p + u.momentum p + v.momentum p))⁻¹ •
        joinThree (t.current p ε c) (u.current p ε c) (v.current p ε c)

/-- Omit the external root propagator, avoiding on-shell division by zero. -/
def Tree.amputated {n : ℕ} (p ε : Fin n → R4) (c : Fin n → ColorIndex) : Tree n → Current
  | .leaf i => fun a => if a = c i then ε i else 0
  | .cubic t u =>
      joinTwo (t.momentum p) (u.momentum p) (t.current p ε c) (u.current p ε c)
  | .quartic t u v =>
      joinThree (t.current p ε c) (u.current p ε c) (v.current p ε c)

/-- Explicit nonresonance: Lean's total division is not a physical pole value. -/
def Tree.Regular {n : ℕ} (p : Fin n → R4) : Tree n → Prop
  | .leaf _ => True
  | .cubic t u => t.Regular p ∧ u.Regular p ∧
      dot (t.momentum p + u.momentum p) (t.momentum p + u.momentum p) ≠ 0
  | .quartic t u v => t.Regular p ∧ u.Regular p ∧ v.Regular p ∧
      dot (t.momentum p + u.momentum p + v.momentum p)
        (t.momentum p + u.momentum p + v.momentum p) ≠ 0

def Tree.AmputatedRegular {n : ℕ} (p : Fin n → R4) : Tree n → Prop
  | .leaf _ => True
  | .cubic t u => t.Regular p ∧ u.Regular p
  | .quartic t u v => t.Regular p ∧ u.Regular p ∧ v.Regular p

/-- A finite enumeration of all trees of bounded height, before canonical and
leaf-set filtering. This is a definition by finite sums, not an assumed set of diagrams. -/
def treesUpTo (n : ℕ) : ℕ → Finset (Tree n)
  | 0 => Finset.univ.image Tree.leaf
  | d+1 => Finset.univ.image Tree.leaf ∪
      ((treesUpTo n d ×ˢ treesUpTo n d).image (fun x => Tree.cubic x.1 x.2) ∪
      ((treesUpTo n d ×ˢ treesUpTo n d) ×ˢ treesUpTo n d).image
        (fun x => Tree.quartic x.1.1 x.1.2 x.2))

theorem mem_treesUpTo {n d : ℕ} (t : Tree n) :
    t ∈ treesUpTo n d ↔ t.height ≤ d := by
  induction d generalizing t with
  | zero => cases t <;> simp [treesUpTo, Tree.height]
  | succ d ih =>
      cases t <;> simp [treesUpTo, Tree.height, ih, and_assoc]

/-- Canonical trees with exactly the prescribed external leaf set, each used once. -/
def diagrams {n : ℕ} (S : Finset (Fin n)) : Finset (Tree n) :=
  (treesUpTo n (S.card-1)).filter fun t =>
    t.Canonical ∧ t.leaves.Nodup ∧ t.leaves.toFinset = S

theorem mem_diagrams {n : ℕ} (S : Finset (Fin n)) (t : Tree n) :
    t ∈ diagrams S ↔ t.Canonical ∧ t.leaves.Nodup ∧ t.leaves.toFinset = S := by
  rw [diagrams, Finset.mem_filter, mem_treesUpTo]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_,h⟩
    have hcard : t.leaves.length = S.card := by
      rw [← h.2.2, List.toFinset_card_of_nodup h.2.1]
    have := t.height_lt_leaves
    omega

/-- Sum of amputated tree currents, without a distinguished external root polarization. -/
def amputatedCurrent {n : ℕ} (p ε : Fin n → R4) (c : Fin n → ColorIndex)
    (S : Finset (Fin n)) : Current := ∑ t ∈ diagrams S, t.amputated p ε c

/-- Full color-dressed diagram amplitude, with external root `root`. The phase is
`-(I^(N-3))`: for N=3,4,5 it is -1,-i,+1 respectively. At least three external
legs and nonzero internal channels are required for its physical interpretation. -/
def amplitude {n : ℕ} (p ε : Fin n → R4) (c : Fin n → ColorIndex) (root : Fin n) : ℂ :=
  -(Complex.I ^ (n-3)) *
    (dot (ε root) (amputatedCurrent p ε c (Finset.univ.erase root) (c root)) : ℂ)

theorem Tree.leaves_length_one {n : ℕ} (t : Tree n) (h : t.leaves.length = 1) :
    ∃ i, t = .leaf i := by
  cases t with
  | leaf i => exact ⟨i,rfl⟩
  | cubic t u =>
      have := t.leaves_nonempty
      have := u.leaves_nonempty
      simp only [Tree.leaves, List.length_append] at h
      omega
  | quartic t u v =>
      have := t.leaves_nonempty
      have := u.leaves_nonempty
      have := v.leaves_nonempty
      simp only [Tree.leaves, List.length_append] at h
      omega

theorem Tree.leaves_length_two {n : ℕ} (t : Tree n) (h : t.leaves.length = 2) :
    ∃ i j, t = .cubic (.leaf i) (.leaf j) := by
  cases t with
  | leaf i => simp [Tree.leaves] at h
  | cubic t u =>
      have := t.leaves_nonempty
      have := u.leaves_nonempty
      simp only [Tree.leaves, List.length_append] at h
      obtain ⟨i,rfl⟩ := t.leaves_length_one (by omega)
      obtain ⟨j,rfl⟩ := u.leaves_length_one (by omega)
      exact ⟨i,j,rfl⟩
  | quartic t u v =>
      have := t.leaves_nonempty
      have := u.leaves_nonempty
      have := v.leaves_nonempty
      simp only [Tree.leaves, List.length_append] at h
      omega

theorem Tree.leaves_length_three {n : ℕ} (t : Tree n) (h : t.leaves.length = 3) :
    (∃ i j k, t = .cubic (.leaf i) (.cubic (.leaf j) (.leaf k))) ∨
    (∃ i j k, t = .cubic (.cubic (.leaf i) (.leaf j)) (.leaf k)) ∨
    (∃ i j k, t = .quartic (.leaf i) (.leaf j) (.leaf k)) := by
  cases t with
  | leaf i => simp [Tree.leaves] at h
  | cubic t u =>
      have := t.leaves_nonempty
      have := u.leaves_nonempty
      simp only [Tree.leaves, List.length_append] at h
      by_cases ht : t.leaves.length = 1
      · obtain ⟨i,rfl⟩ := t.leaves_length_one ht
        obtain ⟨j,k,rfl⟩ := u.leaves_length_two (by simp only [Tree.leaves, List.length_singleton] at h; omega)
        exact Or.inl ⟨i,j,k,rfl⟩
      · obtain ⟨i,j,rfl⟩ := t.leaves_length_two (by omega)
        obtain ⟨k,rfl⟩ := u.leaves_length_one (by simp only [Tree.leaves, List.length_append, List.length_singleton] at h; omega)
        exact Or.inr (Or.inl ⟨i,j,k,rfl⟩)
  | quartic t u v =>
      have := t.leaves_nonempty
      have := u.leaves_nonempty
      have := v.leaves_nonempty
      simp only [Tree.leaves, List.length_append] at h
      have ht : t.leaves.length = 1 := by omega
      have hu : u.leaves.length = 1 := by omega
      have hv : v.leaves.length = 1 := by omega
      obtain ⟨i,rfl⟩ := t.leaves_length_one ht
      obtain ⟨j,rfl⟩ := u.leaves_length_one hu
      obtain ⟨k,rfl⟩ := v.leaves_length_one hv
      exact Or.inr (Or.inr ⟨i,j,k,rfl⟩)

def fourTrees : Finset (Tree 4) :=
  {.cubic (.leaf 1) (.cubic (.leaf 2) (.leaf 3)),
   .cubic (.cubic (.leaf 1) (.leaf 2)) (.leaf 3),
   .cubic (.cubic (.leaf 1) (.leaf 3)) (.leaf 2),
   .quartic (.leaf 1) (.leaf 2) (.leaf 3)}

set_option maxHeartbeats 2000000 in
theorem four_diagrams : diagrams (Finset.univ.erase (0 : Fin 4)) = fourTrees := by
  ext t
  rw [mem_diagrams]
  constructor
  · intro h
    have hc : t.leaves.length = 3 := by
      have hh := congrArg Finset.card h.2.2
      rw [List.toFinset_card_of_nodup h.2.1] at hh
      norm_num at hh
      exact hh
    rcases t.leaves_length_three hc with ⟨i,j,k,rfl⟩ | ⟨i,j,k,rfl⟩ | ⟨i,j,k,rfl⟩ <;>
      fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp_all [Tree.Canonical, Tree.minimum, Tree.leaves, fourTrees]
    all_goals
      have hh := congrArg (fun s : Finset (Fin 4) => (0 : Fin 4) ∈ s) h
      simp at hh
  · intro h
    simp only [fourTrees, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl <;>
      decide +kernel

theorem dot_sum_right {ι : Type*} [Fintype ι] (A : R4) (B : ι → R4) :
    dot A (∑ i, B i) = ∑ i, dot A (B i) := by
  simp only [dot, Finset.sum_apply, Finset.mul_sum, Finset.sum_sub_distrib]

theorem dot_smul_right (A B : R4) (x : ℝ) : dot A (x • B) = x * dot A B := by
  simp only [dot, Pi.smul_apply, smul_eq_mul]
  ring

@[simp] theorem cubicVertex_zero_left (a b c : ColorIndex) (p q C : R4) :
    cubicVertex a b c p q 0 C = 0 := by
  funext μ
  simp [cubicVertex, cubicCurrent, dot]

@[simp] theorem cubicVertex_zero_right (a b c : ColorIndex) (p q B : R4) :
    cubicVertex a b c p q B 0 = 0 := by
  rw [← cubicVertex_swap]
  exact cubicVertex_zero_left _ _ _ _ _ _

theorem joinTwo_leaf_left (p q B : R4) (C : Current) (b : ColorIndex) (a : ColorIndex) :
    joinTwo p q (fun x => if x = b then B else 0) C a =
      ∑ c, cubicVertex a b c p q B (C c) := by
  unfold joinTwo
  rw [Finset.sum_eq_single b]
  · simp
  · intro x _ hx
    simp [hx]
  · simp

theorem joinTwo_leaves (p q B C : R4) (b c a : ColorIndex) :
    joinTwo p q (fun x => if x = b then B else 0)
      (fun x => if x = c then C else 0) a = cubicVertex a b c p q B C := by
  rw [joinTwo_leaf_left, Finset.sum_eq_single c]
  · simp
  · intro x _ hx
    simp [hx]
  · simp

@[simp] theorem quarticVertex_zero_first (a b c d : ColorIndex) (C D : R4) :
    quarticVertex a b c d 0 C D = 0 := by
  funext μ
  simp [quarticVertex, dot]

@[simp] theorem quarticVertex_zero_second (a b c d : ColorIndex) (B D : R4) :
    quarticVertex a b c d B 0 D = 0 := by
  rw [← quarticVertex_swap_first]
  exact quarticVertex_zero_first _ _ _ _ _ _

@[simp] theorem quarticVertex_zero_third (a b c d : ColorIndex) (B C : R4) :
    quarticVertex a b c d B C 0 = 0 := by
  rw [← quarticVertex_swap_last]
  exact quarticVertex_zero_second _ _ _ _ _ _

theorem joinThree_leaves (B C D : R4) (b c d a : ColorIndex) :
    joinThree (fun x => if x = b then B else 0)
      (fun x => if x = c then C else 0)
      (fun x => if x = d then D else 0) a = quarticVertex a b c d B C D := by
  unfold joinThree
  rw [Finset.sum_eq_single b]
  · simp only [ite_true]
    rw [Finset.sum_eq_single c]
    · simp only [ite_true]
      rw [Finset.sum_eq_single d]
      · simp
      · intro x _ hx; simp [hx]
      · simp
    · intro x _ hx; simp [hx]
    · simp
  · intro x _ hx; simp [hx]
  · simp

theorem quarticVertex_contraction (a b c d : ColorIndex) (A B C D : R4) :
    dot A (quarticVertex a b c d B C D) =
    (∑ e, structureConstant a b e * structureConstant c d e) *
      (dot A C * dot B D - dot A D * dot B C) +
    (∑ e, structureConstant a c e * structureConstant b d e) *
      (dot A B * dot C D - dot A D * dot B C) +
    (∑ e, structureConstant a d e * structureConstant b c e) *
      (dot A B * dot C D - dot A C * dot B D) := by
  simp only [dot, quarticVertex, Finset.mul_sum, Finset.sum_mul]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  ring

theorem four_quartic (ε : Fin 4 → R4) (c : Fin 4 → ColorIndex) :
    dot (ε 0) ((Tree.quartic (.leaf 1) (.leaf 2) (.leaf 3)).amputated momentum ε c (c 0)) =
      contact ε c := by
  simp only [Tree.amputated, Tree.current, joinThree_leaves]
  rw [quarticVertex_contraction]
  rfl

theorem f_cyclic (a b c : ColorIndex) :
    structureConstant a b c = structureConstant c a b := by
  unfold structureConstant
  rw [AdjointColor.real_G_cyclic c a b]

theorem cubicCurrent_smul_right (p q r B C : R4) (x : ℝ) :
    cubicCurrent p q r B (x • C) = x • cubicCurrent p q r B C := by
  funext μ
  simp only [cubicCurrent, dot, Pi.smul_apply, smul_eq_mul]
  ring

theorem cubicCurrent_cyclic (p q A B C : R4) :
    dot A (cubicCurrent q (-(p+q)) p B C) =
      dot (cubicCurrent p q (-(p+q)) A B) C := by
  simp only [cubicCurrent, dot, Pi.sub_apply, Pi.neg_apply, Pi.add_apply]
  ring

theorem pair_tree_current (p ε : Fin 4 → R4) (c : Fin 4 → ColorIndex)
    (i j : Fin 4) (a : ColorIndex) :
    (Tree.cubic (.leaf i) (.leaf j)).current p ε c a =
      (dot (p i+p j) (p i+p j))⁻¹ • cubicVertex a (c i) (c j) (p i) (p j) (ε i) (ε j) := by
  simp only [Tree.current, Tree.momentum, Pi.smul_apply, joinTwo_leaves]

/-- A single rooted exchange agrees with the ordinary two-cubic-vertex diagram. -/
theorem rooted_exchange (ε : Fin 4 → R4) (c : Fin 4 → ColorIndex)
    (i j k : Fin 4)
    (hp : momentum j + momentum k = -(momentum 0 + momentum i))
    (hd : denominator j k = denominator 0 i) :
    dot (ε 0) ((Tree.cubic (.leaf i) (.cubic (.leaf j) (.leaf k))).amputated momentum ε c (c 0)) =
      exchange ε c 0 i j k := by
  simp only [Tree.amputated, Tree.momentum, Tree.current]
  rw [joinTwo_leaf_left, dot_sum_right]
  unfold exchange colorFactor
  rw [Finset.sum_mul, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro a _
  simp only [Pi.smul_apply, joinTwo_leaves]
  change dot (ε 0) (cubicVertex (c 0) (c i) a (momentum i)
    (momentum j + momentum k) (ε i)
    ((denominator j k)⁻¹ • cubicVertex a (c j) (c k)
      (momentum j) (momentum k) (ε j) (ε k))) = _
  rw [hd]
  unfold cubicVertex
  rw [f_cyclic (c i) a (c 0), smul_smul, cubicCurrent_smul_right,
    smul_smul, dot_smul_right]
  rw [hp]
  have he : -(momentum i + -(momentum 0 + momentum i)) = momentum 0 := by
    funext μ
    simp only [Pi.neg_apply, Pi.add_apply]
    ring
  rw [he, cubicCurrent_cyclic]
  unfold pairCurrent
  rw [hp, neg_neg]
  ring

theorem four_exchange_s (ε : Fin 4 → R4) (c : Fin 4 → ColorIndex) :
    dot (ε 0) ((Tree.cubic (.leaf 1) (.cubic (.leaf 2) (.leaf 3))).amputated momentum ε c (c 0)) =
      exchange ε c 0 1 2 3 := by
  apply rooted_exchange
  · funext μ; fin_cases μ <;> norm_num [momentum]
  · norm_num [denominator, momentum, dot]

theorem four_exchange_t (ε : Fin 4 → R4) (c : Fin 4 → ColorIndex) :
    dot (ε 0) ((Tree.cubic (.cubic (.leaf 1) (.leaf 3)) (.leaf 2)).amputated momentum ε c (c 0)) =
      exchange ε c 0 2 1 3 := by
  change dot (ε 0) (joinTwo _ _ _ _ (c 0)) = _
  rw [joinTwo_swap]
  apply rooted_exchange
  · funext μ; fin_cases μ <;> norm_num [momentum]
  · norm_num [denominator, momentum, dot]

theorem four_exchange_u (ε : Fin 4 → R4) (c : Fin 4 → ColorIndex) :
    dot (ε 0) ((Tree.cubic (.cubic (.leaf 1) (.leaf 2)) (.leaf 3)).amputated momentum ε c (c 0)) =
      exchange ε c 0 3 1 2 := by
  change dot (ε 0) (joinTwo _ _ _ _ (c 0)) = _
  rw [joinTwo_swap]
  apply rooted_exchange
  · funext μ; fin_cases μ <;> norm_num [momentum]
  · norm_num [denominator, momentum, dot]

theorem dot_add_right (A B C : R4) : dot A (B+C) = dot A B + dot A C := by
  simp only [dot, Pi.add_apply]
  ring

/-- Agreement for every color tuple and all four polarization vectors, not just
one nonzero witness. The momenta are the explicit nonsingular seed momenta. -/
theorem amplitude_four_eq (ε : Fin 4 → R4) (c : Fin 4 → ColorIndex) :
    amplitude momentum ε c 0 = feynmanAmplitude ε c := by
  rw [feynmanAmplitude_eq]
  unfold amplitude amputatedCurrent
  rw [four_diagrams]
  simp only [Finset.sum_apply]
  simp [fourTrees, Finset.sum_insert]
  simp only [dot_add_right, four_exchange_s, four_exchange_t,
    four_exchange_u, four_quartic]
  norm_num [strippedAmplitude]
  ring

/-- Physical external data are explicit hypotheses for future Ward/soft results. -/
def PhysicalData {n : ℕ} (p ε : Fin n → R4) : Prop :=
  (∑ i, p i) = 0 ∧ ∀ i, dot (p i) (p i) = 0 ∧ dot (p i) (ε i) = 0

/-- Only internal channels are constrained; the external root is on shell. -/
def Nonresonant {n : ℕ} (p : Fin n → R4) (root : Fin n) : Prop :=
  ∀ t ∈ diagrams (Finset.univ.erase root), t.AmputatedRegular p

theorem four_physical_data (h : Polarizations) :
    PhysicalData momentum (fun i => polarization i (h i)) :=
  ⟨momentum_conservation, fun i => ⟨momentum_null i, polarization_transverse i (h i)⟩⟩

set_option linter.constructorNameAsVariable false in
theorem four_nonresonant : Nonresonant momentum 0 := by
  intro t ht
  rw [four_diagrams] at ht
  simp only [fourTrees, Finset.mem_insert, Finset.mem_singleton] at ht
  have h23 : dot (momentum 2 + momentum 3) (momentum 2 + momentum 3) ≠ 0 := by
    norm_num [momentum, dot]
  have h12 : dot (momentum 1 + momentum 2) (momentum 1 + momentum 2) ≠ 0 := by
    norm_num [momentum, dot]
  have h13 : dot (momentum 1 + momentum 3) (momentum 1 + momentum 3) ≠ 0 := by
    norm_num [momentum, dot]
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨trivial, trivial, trivial, h23⟩
  · exact ⟨⟨trivial, trivial, h12⟩, trivial⟩
  · exact ⟨⟨trivial, trivial, h13⟩, trivial⟩
  · exact ⟨trivial, trivial, trivial⟩

def Tree.cubicCount {n : ℕ} : Tree n → ℕ
  | .leaf _ => 0
  | .cubic t u => t.cubicCount + u.cubicCount + 1
  | .quartic t u v => t.cubicCount + u.cubicCount + v.cubicCount

def Tree.quarticCount {n : ℕ} : Tree n → ℕ
  | .leaf _ => 0
  | .cubic t u => t.quarticCount + u.quarticCount
  | .quartic t u v => t.quarticCount + u.quarticCount + v.quarticCount + 1

theorem Tree.leaves_length_eq_vertices {n : ℕ} (t : Tree n) :
    t.leaves.length = t.cubicCount + 2*t.quarticCount + 1 := by
  induction t with
  | leaf i => rfl
  | cubic t u ht hu =>
      simp only [Tree.leaves, List.length_append, Tree.cubicCount, Tree.quarticCount]
      omega
  | quartic t u v ht hu hv =>
      simp only [Tree.leaves, List.length_append, Tree.cubicCount, Tree.quarticCount]
      omega

/-- The literal vertex/propagator phases have a common value. There are a cubic
vertices, b quartic vertices, and a+b-1 internal propagators in an amputated tree. -/
theorem common_diagram_phase (a b : ℕ) (h : 0 < a+b) :
    (-1 : ℂ)^a * (-Complex.I)^b * (-Complex.I)^(a+b-1) =
      -(Complex.I^(a+2*b-1)) := by
  rw [← neg_one_mul (Complex.I^(a+2*b-1))]
  rw [← Complex.I_sq, ← Complex.I_pow_three]
  simp only [← pow_mul, ← pow_add]
  rw [Complex.I_pow_eq_pow_mod, Complex.I_pow_eq_pow_mod (2+(a+2*b-1))]
  congr 1
  omega

#print axioms common_diagram_phase
#print axioms Tree.leaves_length_eq_vertices
#print axioms amplitude_four_eq
#print axioms four_nonresonant
#print axioms rooted_exchange
#print axioms four_quartic
#print axioms four_diagrams
#print axioms mem_treesUpTo
#print axioms mem_diagrams
#print axioms cubicVertex_swap
#print axioms quarticVertex_swap_first
#print axioms quarticVertex_swap_last
#print axioms Tree.height_lt_leaves
end Color.TreeAmplitudeModel
