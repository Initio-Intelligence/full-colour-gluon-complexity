import GluonHardness.TreePartitionRefinement

/-! Exact separation of external singleton channels from regular root cuts. -/
noncomputable section
namespace Color.TreeSoftPartitions
open TreePartitions TreePartitionRefinement TreeAmplitudeModel FourGluonSeed

def RegularBinary {n : ℕ} {S : Finset (Fin n)} (P : BinaryPartition S) : Prop :=
  2 ≤ P.val.1.card ∧ 2 ≤ P.val.2.card

instance {n : ℕ} {S : Finset (Fin n)} : DecidablePred (@RegularBinary n S) :=
  fun P => inferInstanceAs (Decidable (2 ≤ P.val.1.card ∧ 2 ≤ P.val.2.card))

theorem binary_card {n : ℕ} {S : Finset (Fin n)} (P : BinaryPartition S) :
    P.val.1.card + P.val.2.card = S.card := by
  rw [← Finset.card_union_of_disjoint P.property.2.2.1, P.property.2.2.2.1]

theorem regular_binary_bounds {n : ℕ} {S : Finset (Fin n)} (P : BinaryPartition S)
    (h : RegularBinary P) :
    2 ≤ P.val.1.card ∧ P.val.1.card ≤ S.card - 2 ∧
    2 ≤ P.val.2.card ∧ P.val.2.card ≤ S.card - 2 := by
  have hc := binary_card P
  unfold RegularBinary at h
  omega

theorem singleton_complement_card {n : ℕ} (S : Finset (Fin n)) (i : S) :
    (S.erase i.val).card = S.card - 1 := Finset.card_erase_of_mem i.property

def singletonCut {n : ℕ} (S : Finset (Fin n)) (hS : 3 ≤ S.card) (i : S) :
    BinaryPartition S :=
  ((orderedBinaryEquiv S) ⟨({i.val}, S.erase i.val), Finset.singleton_nonempty _,
    Finset.card_pos.mp (by rw [singleton_complement_card S i]; omega),
    by simp, by simp [i.property]⟩).1

theorem singletonCut_cases {n : ℕ} (S : Finset (Fin n)) (hS : 3 ≤ S.card) (i : S) :
    (singletonCut S hS i).val = ({i.val}, S.erase i.val) ∨
    (singletonCut S hS i).val = (S.erase i.val, {i.val}) := by
  by_cases h : minimumLabel ({i.val} : Finset (Fin n)) < minimumLabel (S.erase i.val)
  · simp [singletonCut, orderedBinaryEquiv, h]
  · simp [singletonCut, orderedBinaryEquiv, h]

theorem singletonCut_not_regular {n : ℕ} (S : Finset (Fin n)) (hS : 3 ≤ S.card) (i : S) :
    ¬ RegularBinary (singletonCut S hS i) := by
  rcases singletonCut_cases S hS i with h | h <;> simp [RegularBinary, h]

theorem singletonCut_injective {n : ℕ} (S : Finset (Fin n)) (hS : 3 ≤ S.card) :
    Function.Injective (singletonCut S hS) := by
  intro i j he
  have hv := congrArg Subtype.val he
  have hi := singleton_complement_card S i
  have hj := singleton_complement_card S j
  rcases singletonCut_cases S hS i with h | h <;>
    rcases singletonCut_cases S hS j with k | k
  · have : i.val = j.val := by simpa [h,k] using congrArg Prod.fst hv
    exact Subtype.ext this
  · have : (S.erase j.val).card = 1 := by
      have hh := congrArg (fun p => p.1.card) hv
      simpa [h,k] using hh.symm
    omega
  · have : (S.erase i.val).card = 1 := by
      have hh := congrArg (fun p => p.1.card) hv
      simpa [h,k] using hh
    omega
  · have : i.val = j.val := by simpa [h,k] using congrArg Prod.snd hv
    exact Subtype.ext this

/-- Canonical ordering rules out two distinct orientations of the same cut. -/
theorem binary_eq_of_or {n : ℕ} {S : Finset (Fin n)} (P Q : BinaryPartition S)
    (h : P.val = Q.val ∨ P.val = (Q.val.2,Q.val.1)) : P = Q := by
  rcases h with h | h
  · exact Subtype.ext h
  · have hp := P.property.2.2.2.2
    have hq := Q.property.2.2.2.2
    rw [h] at hp
    exact False.elim ((lt_asymm hp hq))

theorem complement_of_singleton {n : ℕ} {S B : Finset (Fin n)} {i : Fin n}
    (hd : Disjoint ({i} : Finset (Fin n)) B) (hu : {i} ∪ B = S) :
    i ∈ S ∧ B = S.erase i := by
  have hi : i ∉ B := by simpa using hd
  constructor
  · rw [← hu]; simp
  · rw [← hu]
    ext j
    by_cases h : j = i
    · subst j; simp [hi]
    · simp [h]

theorem singletonCut_surjective {n : ℕ} (S : Finset (Fin n)) (hS : 3 ≤ S.card)
    (P : BinaryPartition S) (hP : ¬ RegularBinary P) :
    ∃ i : S, singletonCut S hS i = P := by
  have ha := Finset.card_pos.mpr P.property.1
  have hb := Finset.card_pos.mpr P.property.2.1
  have hor : P.val.1.card = 1 ∨ P.val.2.card = 1 := by
    unfold RegularBinary at hP
    omega
  rcases hor with h | h
  · obtain ⟨i,hi⟩ := Finset.card_eq_one.mp h
    have hd := P.property.2.2.1
    have hu := P.property.2.2.2.1
    rw [hi] at hd hu
    obtain ⟨hiS,hB⟩ := complement_of_singleton hd hu
    refine ⟨⟨i,hiS⟩, binary_eq_of_or _ P ?_⟩
    rcases singletonCut_cases S hS ⟨i,hiS⟩ with h | h
    · left
      change (singletonCut S hS ⟨i,hiS⟩).val = (P.val.1,P.val.2)
      simpa [hi,hB] using h
    · right; simpa [hi,hB] using h
  · obtain ⟨i,hi⟩ := Finset.card_eq_one.mp h
    have hd := P.property.2.2.1.symm
    have hu : P.val.2 ∪ P.val.1 = S := by rw [Finset.union_comm]; exact P.property.2.2.2.1
    rw [hi] at hd hu
    obtain ⟨hiS,hA⟩ := complement_of_singleton hd hu
    refine ⟨⟨i,hiS⟩, binary_eq_of_or _ P ?_⟩
    rcases singletonCut_cases S hS ⟨i,hiS⟩ with h | h
    · right; simpa [hi,hA] using h
    · left
      change (singletonCut S hS ⟨i,hiS⟩).val = (P.val.1,P.val.2)
      simpa [hi,hA] using h

def singletonCutEquiv {n : ℕ} (S : Finset (Fin n)) (hS : 3 ≤ S.card) :
    S ≃ {P : BinaryPartition S // ¬ RegularBinary P} :=
  Equiv.ofBijective (fun i => ⟨singletonCut S hS i, singletonCut_not_regular S hS i⟩)
    ⟨by intro i j h; exact singletonCut_injective S hS (congrArg Subtype.val h), by
      rintro ⟨P,hP⟩
      obtain ⟨i,hi⟩ := singletonCut_surjective S hS P hP
      exact ⟨i, Subtype.ext hi⟩⟩

/-- Every external label gives exactly one singleton channel. The other channels
have two blocks of cardinality at least two. Symmetry orients the singleton first. -/
theorem sum_binary_singleton_regular {n : ℕ} {V : Type*} [AddCommMonoid V]
    (S : Finset (Fin n)) (hS : 3 ≤ S.card)
    (F : Finset (Fin n) → Finset (Fin n) → V)
    (hF : ∀ A B, F A B = F B A) :
    (∑ P : BinaryPartition S, F P.val.1 P.val.2) =
      (∑ i : S, F {i.val} (S.erase i.val)) +
      ∑ P : {P : BinaryPartition S // RegularBinary P}, F P.val.val.1 P.val.val.2 := by
  classical
  rw [← Fintype.sum_subtype_add_sum_subtype (fun P : BinaryPartition S => RegularBinary P)
    (fun P => F P.val.1 P.val.2), add_comm]
  congr 1
  rw [← (singletonCutEquiv S hS).sum_comp
    (fun P : {P : BinaryPartition S // ¬ RegularBinary P} => F P.val.val.1 P.val.val.2)]
  apply Finset.sum_congr rfl
  intro i _
  change F (singletonCut S hS i).val.1 (singletonCut S hS i).val.2 = _
  rcases singletonCut_cases S hS i with h | h
  · simp [h]
  · simpa [h] using hF (S.erase i.val) {i.val}

/-- The same exact split for actual cubic joins of arbitrary block currents. -/
theorem sum_joinTwo_singleton_regular {n : ℕ}
    (S : Finset (Fin n)) (hS : 3 ≤ S.card)
    (p : Finset (Fin n) → R4) (J : Finset (Fin n) → Current) :
    (∑ P : BinaryPartition S, joinTwo (p P.val.1) (p P.val.2) (J P.val.1) (J P.val.2)) =
      (∑ i : S, joinTwo (p {i.val}) (p (S.erase i.val)) (J {i.val}) (J (S.erase i.val))) +
      ∑ P : {P : BinaryPartition S // RegularBinary P},
        joinTwo (p P.val.val.1) (p P.val.val.2) (J P.val.val.1) (J P.val.val.2) := by
  apply sum_binary_singleton_regular S hS (fun A B => joinTwo (p A) (p B) (J A) (J B))
  intro A B
  exact (joinTwo_swap (p A) (p B) (J A) (J B)).symm

theorem ternary_card {n : ℕ} {S : Finset (Fin n)} (P : TernaryPartition S) :
    P.val.1.1.card + P.val.1.2.card + P.val.2.card = S.card := by
  rw [← Finset.card_union_of_disjoint P.property.2.2.2.1,
    ← Finset.card_union_of_disjoint P.property.2.2.2.2.1,
    P.property.2.2.2.2.2.1]

/-- Each ternary block leaves at least two labels outside itself. -/
theorem ternary_block_bounds {n : ℕ} {S : Finset (Fin n)} (P : TernaryPartition S) :
    P.val.1.1.card ≤ S.card - 2 ∧ P.val.1.2.card ≤ S.card - 2 ∧
      P.val.2.card ≤ S.card - 2 := by
  have h := ternary_card P
  have ha := Finset.card_pos.mpr P.property.1
  have hb := Finset.card_pos.mpr P.property.2.1
  have hc := Finset.card_pos.mpr P.property.2.2.1
  omega

#print axioms singletonCutEquiv
#print axioms sum_binary_singleton_regular
#print axioms sum_joinTwo_singleton_regular
#print axioms regular_binary_bounds
#print axioms ternary_block_bounds
end Color.TreeSoftPartitions
