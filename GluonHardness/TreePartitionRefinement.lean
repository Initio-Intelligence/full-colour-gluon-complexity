import GluonHardness.TreeCurrentRecursion

/-! Exact finite partition refinements for the global current divergence. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable section
namespace Color.TreePartitionRefinement
open TreePartitions

abbrev OrderedBinaryPartition {n : ℕ} (S : Finset (Fin n)) :=
  {P : Finset (Fin n) × Finset (Fin n) // P.1.Nonempty ∧ P.2.Nonempty ∧
    Disjoint P.1 P.2 ∧ P.1 ∪ P.2 = S}

theorem minimumLabel_ne {n : ℕ} {A B : Finset (Fin n)}
    (hA : A.Nonempty) (hB : B.Nonempty) (hd : Disjoint A B) :
    minimumLabel A ≠ minimumLabel B := by
  obtain ⟨a,ha,he⟩ := Finset.exists_mem_eq_inf A hA (fun i => (i.val : WithTop ℕ))
  obtain ⟨b,hb,hf⟩ := Finset.exists_mem_eq_inf B hB (fun i => (i.val : WithTop ℕ))
  intro h
  have hab : a = b := by
    apply Fin.ext
    exact_mod_cast (he.symm.trans (h.trans hf))
  exact Finset.disjoint_left.mp hd ha (hab ▸ hb)

def binaryUnsort {n : ℕ} {S : Finset (Fin n)} (P : BinaryPartition S) :
    Bool → OrderedBinaryPartition S
  | false => ⟨P.val, P.property.1,P.property.2.1,P.property.2.2.1,P.property.2.2.2.1⟩
  | true => ⟨(P.val.2,P.val.1),P.property.2.1,P.property.1,
      P.property.2.2.1.symm,by rw [Finset.union_comm]; exact P.property.2.2.2.1⟩

def orderedBinaryEquiv {n : ℕ} (S : Finset (Fin n)) :
    OrderedBinaryPartition S ≃ BinaryPartition S × Bool where
  toFun P := if h : minimumLabel P.val.1 < minimumLabel P.val.2 then
      (⟨P.val,P.property.1,P.property.2.1,P.property.2.2.1,P.property.2.2.2,h⟩,false)
    else (⟨(P.val.2,P.val.1),P.property.2.1,P.property.1,P.property.2.2.1.symm,
      by rw [Finset.union_comm]; exact P.property.2.2.2,
      lt_of_le_of_ne (le_of_not_gt h)
        (minimumLabel_ne P.property.2.1 P.property.1 P.property.2.2.1.symm)⟩,true)
  invFun x := binaryUnsort x.1 x.2
  left_inv P := by dsimp; split <;> rfl
  right_inv x := by
    rcases x with ⟨P,b⟩
    cases b
    · dsimp only [binaryUnsort]
      split
      · rfl
      · rename_i h
        exact (h P.property.2.2.2.2).elim
    · dsimp only [binaryUnsort]
      split
      · rename_i h
        exact ((not_lt_of_gt P.property.2.2.2.2) h).elim
      · rfl

theorem sum_orderedBinary {n : ℕ} {V : Type*} [AddCommMonoid V]
    (S : Finset (Fin n)) (F : Finset (Fin n) → Finset (Fin n) → V) :
    (∑ P : OrderedBinaryPartition S, F P.val.1 P.val.2) =
      ∑ P : BinaryPartition S, (F P.val.1 P.val.2 + F P.val.2 P.val.1) := by
  rw [← (orderedBinaryEquiv S).symm.sum_comp
    (fun P : OrderedBinaryPartition S => F P.val.1 P.val.2), Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro P _
  simp [orderedBinaryEquiv, binaryUnsort, add_comm]

def ValidThree {n : ℕ} (S A B C : Finset (Fin n)) : Prop :=
  A.Nonempty ∧ B.Nonempty ∧ C.Nonempty ∧ Disjoint A B ∧ Disjoint A C ∧
    Disjoint B C ∧ (A ∪ B) ∪ C = S

theorem validThree_swap_first {n : ℕ} {S A B C : Finset (Fin n)}
    (h : ValidThree S A B C) : ValidThree S B A C := by
  rcases h with ⟨hA,hB,hC,hAB,hAC,hBC,hu⟩
  exact ⟨hB,hA,hC,hAB.symm,hBC,hAC,by simpa [Finset.union_comm A B] using hu⟩

theorem validThree_swap_last {n : ℕ} {S A B C : Finset (Fin n)}
    (h : ValidThree S A B C) : ValidThree S A C B := by
  rcases h with ⟨hA,hB,hC,hAB,hAC,hBC,hu⟩
  refine ⟨hA,hC,hB,hAC,hAB,hBC.symm,?_⟩
  calc (A ∪ C) ∪ B = (A ∪ B) ∪ C := by ac_rfl
       _ = S := hu

theorem ternary_valid {n : ℕ} {S : Finset (Fin n)} (P : TernaryPartition S) :
    ValidThree S P.val.1.1 P.val.1.2 P.val.2 := by
  rcases P.property with ⟨hA,hB,hC,hd,hd',hu,hAB,hBC⟩
  exact ⟨hA,hB,hC,hd,(Finset.disjoint_union_left.mp hd').1,
    (Finset.disjoint_union_left.mp hd').2,hu⟩

def mkTernary {n : ℕ} {S A B C : Finset (Fin n)} (h : ValidThree S A B C)
    (hAB : minimumLabel A < minimumLabel B) (hBC : minimumLabel B < minimumLabel C) :
    TernaryPartition S :=
  ⟨((A,B),C),h.1,h.2.1,h.2.2.1,h.2.2.2.1,
    Finset.disjoint_union_left.mpr ⟨h.2.2.2.2.1,h.2.2.2.2.2.1⟩,
    h.2.2.2.2.2.2,hAB,hBC⟩

abbrev FlatThree {n : ℕ} (S : Finset (Fin n)) :=
  {P : (Finset (Fin n) × Finset (Fin n)) × Finset (Fin n) //
    ValidThree S P.1.1 P.1.2 P.2 ∧ minimumLabel P.1.1 < minimumLabel P.1.2}

def threeUnsort {n : ℕ} {S : Finset (Fin n)} (P : TernaryPartition S)
    (i : Fin 3) : FlatThree S :=
  if i = 0 then ⟨((P.val.1.2,P.val.2),P.val.1.1),
    validThree_swap_last (validThree_swap_first (ternary_valid P)),P.property.2.2.2.2.2.2.2⟩
  else if i = 1 then ⟨((P.val.1.1,P.val.2),P.val.1.2),
    validThree_swap_last (ternary_valid P),
    lt_trans P.property.2.2.2.2.2.2.1 P.property.2.2.2.2.2.2.2⟩
  else ⟨P.val,ternary_valid P,P.property.2.2.2.2.2.2.1⟩

def threeSort {n : ℕ} {S : Finset (Fin n)} (P : FlatThree S) :
    TernaryPartition S × Fin 3 :=
  if hCA : minimumLabel P.val.2 < minimumLabel P.val.1.1 then
    (mkTernary (validThree_swap_first (validThree_swap_last P.property.1)) hCA P.property.2,0)
  else if hCB : minimumLabel P.val.2 < minimumLabel P.val.1.2 then
    (mkTernary (validThree_swap_last P.property.1)
      (lt_of_le_of_ne (le_of_not_gt hCA)
        (minimumLabel_ne P.property.1.1 P.property.1.2.2.1 P.property.1.2.2.2.2.1)) hCB,1)
  else (mkTernary P.property.1 P.property.2
    (lt_of_le_of_ne (le_of_not_gt hCB)
      (minimumLabel_ne P.property.1.2.1 P.property.1.2.2.1 P.property.1.2.2.2.2.2.1)),2)

def flatThreeEquiv {n : ℕ} (S : Finset (Fin n)) :
    FlatThree S ≃ TernaryPartition S × Fin 3 where
  toFun := threeSort
  invFun x := threeUnsort x.1 x.2
  left_inv P := by
    unfold threeSort
    split
    · simp [threeUnsort,mkTernary]
    · split <;> simp [threeUnsort,mkTernary]
  right_inv x := by
    rcases x with ⟨P,i⟩
    have hab := P.property.2.2.2.2.2.2.1
    have hbc := P.property.2.2.2.2.2.2.2
    have hac := lt_trans hab hbc
    fin_cases i <;>
      simp [threeUnsort,threeSort,mkTernary,hab,hbc,
        not_lt_of_gt hab,not_lt_of_gt hbc,not_lt_of_gt hac]

abbrev CubicRefinement {n : ℕ} (S : Finset (Fin n)) :=
  Σ P : OrderedBinaryPartition S, BinaryPartition P.val.1

def flattenCubic {n : ℕ} {S : Finset (Fin n)} (x : CubicRefinement S) : FlatThree S := by
  refine ⟨((x.2.val.1,x.2.val.2),x.1.val.2),?_,x.2.property.2.2.2.2⟩
  have hd : Disjoint (x.2.val.1 ∪ x.2.val.2) x.1.val.2 := by
    rw [x.2.property.2.2.2.1]; exact x.1.property.2.2.1
  exact ⟨x.2.property.1,x.2.property.2.1,x.1.property.2.1,x.2.property.2.2.1,
    (Finset.disjoint_union_left.mp hd).1,(Finset.disjoint_union_left.mp hd).2,
    by rw [x.2.property.2.2.2.1]; exact x.1.property.2.2.2⟩

def unflattenCubic {n : ℕ} {S : Finset (Fin n)} (x : FlatThree S) : CubicRefinement S :=
  ⟨⟨(x.val.1.1 ∪ x.val.1.2,x.val.2),x.property.1.1.mono Finset.subset_union_left,
      x.property.1.2.2.1,
      Finset.disjoint_union_left.mpr ⟨x.property.1.2.2.2.2.1,x.property.1.2.2.2.2.2.1⟩,
      x.property.1.2.2.2.2.2.2⟩,
    ⟨x.val.1,x.property.1.1,x.property.1.2.1,x.property.1.2.2.2.1,rfl,x.property.2⟩⟩

def cubicFlattenEquiv {n : ℕ} (S : Finset (Fin n)) : CubicRefinement S ≃ FlatThree S where
  toFun := flattenCubic
  invFun := unflattenCubic
  left_inv x := by
    rcases x with ⟨⟨⟨A,B⟩,hP⟩,⟨⟨U,V⟩,hQ⟩⟩
    have hu : U ∪ V = A := hQ.2.2.2.1
    subst A
    rfl
  right_inv x := by rfl

/-- Ordered source/free cuts with a cubic source have exactly three refinements
of each canonical three-block partition. -/
def cubicRefinementEquiv {n : ℕ} (S : Finset (Fin n)) :
    CubicRefinement S ≃ TernaryPartition S × Fin 3 :=
  (cubicFlattenEquiv S).trans (flatThreeEquiv S)

theorem sum_cubicRefinement {n : ℕ} {V : Type*} [AddCommMonoid V]
    (S : Finset (Fin n)) (F : Finset (Fin n) → Finset (Fin n) → Finset (Fin n) → V) :
    (∑ P : OrderedBinaryPartition S, ∑ Q : BinaryPartition P.val.1,
      F Q.val.1 Q.val.2 P.val.2) =
    ∑ P : TernaryPartition S,
      (F P.val.1.2 P.val.2 P.val.1.1 + F P.val.1.1 P.val.2 P.val.1.2 +
       F P.val.1.1 P.val.1.2 P.val.2) := by
  change (∑ P, ∑ Q, (fun x : CubicRefinement S =>
    F x.2.val.1 x.2.val.2 x.1.val.2) ⟨P,Q⟩) = _
  rw [← Fintype.sum_sigma (fun x : CubicRefinement S =>
    F x.2.val.1 x.2.val.2 x.1.val.2)]
  rw [← (cubicRefinementEquiv S).symm.sum_comp
    (fun x : CubicRefinement S => F x.2.val.1 x.2.val.2 x.1.val.2),Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro P _
  simp [Fin.sum_univ_succ,cubicRefinementEquiv,cubicFlattenEquiv,flatThreeEquiv,
    threeUnsort,unflattenCubic,Equiv.symm,Equiv.trans,-Equiv.invFun_as_coe,add_assoc]

/-- Four nonempty, disjoint blocks with exactly the specified union. -/
structure ValidFour {n : ℕ} (S A B C D : Finset (Fin n)) : Prop where
  nonemptyA : A.Nonempty
  nonemptyB : B.Nonempty
  nonemptyC : C.Nonempty
  nonemptyD : D.Nonempty
  ab : Disjoint A B
  ac : Disjoint A C
  ad : Disjoint A D
  bc : Disjoint B C
  bd : Disjoint B D
  cd : Disjoint C D
  total : ((A ∪ B) ∪ C) ∪ D = S

instance {n : ℕ} (S A B C D : Finset (Fin n)) : Decidable (ValidFour S A B C D) :=
  Classical.propDecidable _

theorem validFour_swap_first {n : ℕ} {S A B C D : Finset (Fin n)}
    (h : ValidFour S A B C D) : ValidFour S B A C D := by
  refine ⟨h.nonemptyB,h.nonemptyA,h.nonemptyC,h.nonemptyD,
    h.ab.symm,h.bc,h.bd,h.ac,h.ad,h.cd,?_⟩
  simpa [Finset.union_comm A B] using h.total

theorem validFour_swap_middle {n : ℕ} {S A B C D : Finset (Fin n)}
    (h : ValidFour S A B C D) : ValidFour S A C B D := by
  refine ⟨h.nonemptyA,h.nonemptyC,h.nonemptyB,h.nonemptyD,
    h.ac,h.ab,h.ad,h.bc.symm,h.cd,h.bd,?_⟩
  calc ((A ∪ C) ∪ B) ∪ D = ((A ∪ B) ∪ C) ∪ D := by ac_rfl
       _ = S := h.total

theorem validFour_swap_last {n : ℕ} {S A B C D : Finset (Fin n)}
    (h : ValidFour S A B C D) : ValidFour S A B D C := by
  refine ⟨h.nonemptyA,h.nonemptyB,h.nonemptyD,h.nonemptyC,
    h.ab,h.ad,h.ac,h.bd,h.bc,h.cd.symm,?_⟩
  calc ((A ∪ B) ∪ D) ∪ C = ((A ∪ B) ∪ C) ∪ D := by ac_rfl
       _ = S := h.total

theorem validFour_initial {n : ℕ} {S A B C D : Finset (Fin n)}
    (h : ValidFour S A B C D) : ValidThree ((A ∪ B) ∪ C) A B C :=
  ⟨h.nonemptyA,h.nonemptyB,h.nonemptyC,h.ab,h.ac,h.bc,rfl⟩

/-- Canonical four-block partitions, in strictly increasing least-label order. -/
abbrev QuaternaryPartition {n : ℕ} (S : Finset (Fin n)) :=
  {P : ((Finset (Fin n) × Finset (Fin n)) × Finset (Fin n)) × Finset (Fin n) //
    ValidFour S P.1.1.1 P.1.1.2 P.1.2 P.2 ∧
    minimumLabel P.1.1.1 < minimumLabel P.1.1.2 ∧
    minimumLabel P.1.1.2 < minimumLabel P.1.2 ∧ minimumLabel P.1.2 < minimumLabel P.2}

abbrev FlatFour {n : ℕ} (S : Finset (Fin n)) :=
  {P : ((Finset (Fin n) × Finset (Fin n)) × Finset (Fin n)) × Finset (Fin n) //
    ValidFour S P.1.1.1 P.1.1.2 P.1.2 P.2 ∧
    minimumLabel P.1.1.1 < minimumLabel P.1.1.2 ∧ minimumLabel P.1.1.2 < minimumLabel P.1.2}

def mkQuaternary {n : ℕ} {S A B C D : Finset (Fin n)} (h : ValidFour S A B C D)
    (hAB : minimumLabel A < minimumLabel B) (hBC : minimumLabel B < minimumLabel C)
    (hCD : minimumLabel C < minimumLabel D) : QuaternaryPartition S :=
  ⟨(((A,B),C),D),h,hAB,hBC,hCD⟩

theorem minimumLabel_lt_of_not_lt {n : ℕ} {A B : Finset (Fin n)}
    (hA : A.Nonempty) (hB : B.Nonempty) (hd : Disjoint A B)
    (h : ¬ minimumLabel B < minimumLabel A) : minimumLabel A < minimumLabel B :=
  lt_of_le_of_ne (le_of_not_gt h) (minimumLabel_ne hA hB hd)

def fourUnsort {n : ℕ} {S : Finset (Fin n)} (P : QuaternaryPartition S)
    (i : Fin 4) : FlatFour S :=
  if i = 0 then ⟨(((P.val.1.1.2,P.val.1.2),P.val.2),P.val.1.1.1),
    validFour_swap_last (validFour_swap_middle (validFour_swap_first P.property.1)),
    P.property.2.2.1,P.property.2.2.2⟩
  else if i = 1 then ⟨(((P.val.1.1.1,P.val.1.2),P.val.2),P.val.1.1.2),
    validFour_swap_last (validFour_swap_middle P.property.1),
    lt_trans P.property.2.1 P.property.2.2.1,P.property.2.2.2⟩
  else if i = 2 then ⟨(((P.val.1.1.1,P.val.1.1.2),P.val.2),P.val.1.2),
    validFour_swap_last P.property.1,P.property.2.1,
    lt_trans P.property.2.2.1 P.property.2.2.2⟩
  else ⟨P.val,P.property.1,P.property.2.1,P.property.2.2.1⟩

def fourSort {n : ℕ} {S : Finset (Fin n)} (P : FlatFour S) :
    QuaternaryPartition S × Fin 4 :=
  if hDA : minimumLabel P.val.2 < minimumLabel P.val.1.1.1 then
    (mkQuaternary (validFour_swap_first (validFour_swap_middle
      (validFour_swap_last P.property.1))) hDA P.property.2.1 P.property.2.2,0)
  else if hDB : minimumLabel P.val.2 < minimumLabel P.val.1.1.2 then
    (mkQuaternary (validFour_swap_middle (validFour_swap_last P.property.1))
      (minimumLabel_lt_of_not_lt P.property.1.nonemptyA P.property.1.nonemptyD P.property.1.ad hDA)
      hDB P.property.2.2,1)
  else if hDC : minimumLabel P.val.2 < minimumLabel P.val.1.2 then
    (mkQuaternary (validFour_swap_last P.property.1) P.property.2.1
      (minimumLabel_lt_of_not_lt P.property.1.nonemptyB P.property.1.nonemptyD P.property.1.bd hDB)
      hDC,2)
  else (mkQuaternary P.property.1 P.property.2.1 P.property.2.2
    (minimumLabel_lt_of_not_lt P.property.1.nonemptyC P.property.1.nonemptyD P.property.1.cd hDC),3)

def flatFourEquiv {n : ℕ} (S : Finset (Fin n)) :
    FlatFour S ≃ QuaternaryPartition S × Fin 4 where
  toFun := fourSort
  invFun x := fourUnsort x.1 x.2
  left_inv P := by
    unfold fourSort
    split
    · simp [fourUnsort,mkQuaternary]
    · split
      · simp [fourUnsort,mkQuaternary]
      · split <;> simp [fourUnsort,mkQuaternary]
  right_inv x := by
    rcases x with ⟨P,i⟩
    have hab := P.property.2.1
    have hbc := P.property.2.2.1
    have hcd := P.property.2.2.2
    have hac := lt_trans hab hbc
    have hbd := lt_trans hbc hcd
    have had := lt_trans hab hbd
    fin_cases i <;>
      simp [fourUnsort,fourSort,mkQuaternary,hab,hbc,hcd,
        not_lt_of_gt hab,not_lt_of_gt hbc,not_lt_of_gt hcd,
        not_lt_of_gt hac,not_lt_of_gt hbd,not_lt_of_gt had]

abbrev QuarticRefinement {n : ℕ} (S : Finset (Fin n)) :=
  Σ P : OrderedBinaryPartition S, TernaryPartition P.val.1

def flattenQuartic {n : ℕ} {S : Finset (Fin n)} (x : QuarticRefinement S) : FlatFour S := by
  have h := ternary_valid x.2
  have hd : Disjoint ((x.2.val.1.1 ∪ x.2.val.1.2) ∪ x.2.val.2) x.1.val.2 := by
    rw [h.2.2.2.2.2.2]; exact x.1.property.2.2.1
  have hd1 := Finset.disjoint_union_left.mp hd
  have hd2 := Finset.disjoint_union_left.mp hd1.1
  refine ⟨(x.2.val,x.1.val.2),?_,x.2.property.2.2.2.2.2.2.1,x.2.property.2.2.2.2.2.2.2⟩
  exact ⟨h.1,h.2.1,h.2.2.1,x.1.property.2.1,h.2.2.2.1,h.2.2.2.2.1,
    hd2.1,h.2.2.2.2.2.1,hd2.2,hd1.2,
    by rw [h.2.2.2.2.2.2]; exact x.1.property.2.2.2⟩

def unflattenQuartic {n : ℕ} {S : Finset (Fin n)} (x : FlatFour S) : QuarticRefinement S :=
  ⟨⟨((x.val.1.1.1 ∪ x.val.1.1.2) ∪ x.val.1.2,x.val.2),
      (x.property.1.nonemptyA.mono Finset.subset_union_left).mono Finset.subset_union_left,
      x.property.1.nonemptyD,
      Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr ⟨x.property.1.ad,x.property.1.bd⟩,x.property.1.cd⟩,
      x.property.1.total⟩,
    mkTernary (validFour_initial x.property.1) x.property.2.1 x.property.2.2⟩

def quarticFlattenEquiv {n : ℕ} (S : Finset (Fin n)) : QuarticRefinement S ≃ FlatFour S where
  toFun := flattenQuartic
  invFun := unflattenQuartic
  left_inv x := by
    rcases x with ⟨⟨⟨A,B⟩,hP⟩,⟨⟨⟨U,V⟩,W⟩,hQ⟩⟩
    have hu : (U ∪ V) ∪ W = A := hQ.2.2.2.2.2.1
    subst A
    rfl
  right_inv x := by rfl

/-- Ordered source/free cuts with a quartic source have exactly four refinements
of each canonical four-block partition. -/
def quarticRefinementEquiv {n : ℕ} (S : Finset (Fin n)) :
    QuarticRefinement S ≃ QuaternaryPartition S × Fin 4 :=
  (quarticFlattenEquiv S).trans (flatFourEquiv S)

theorem sum_quarticRefinement {n : ℕ} {V : Type*} [AddCommMonoid V]
    (S : Finset (Fin n))
    (F : Finset (Fin n) → Finset (Fin n) → Finset (Fin n) → Finset (Fin n) → V) :
    (∑ P : OrderedBinaryPartition S, ∑ Q : TernaryPartition P.val.1,
      F Q.val.1.1 Q.val.1.2 Q.val.2 P.val.2) =
    ∑ P : QuaternaryPartition S,
      (F P.val.1.1.2 P.val.1.2 P.val.2 P.val.1.1.1 +
       F P.val.1.1.1 P.val.1.2 P.val.2 P.val.1.1.2 +
       F P.val.1.1.1 P.val.1.1.2 P.val.2 P.val.1.2 +
       F P.val.1.1.1 P.val.1.1.2 P.val.1.2 P.val.2) := by
  rw [← Fintype.sum_sigma (fun x : QuarticRefinement S =>
    F x.2.val.1.1 x.2.val.1.2 x.2.val.2 x.1.val.2)]
  rw [← (quarticRefinementEquiv S).symm.sum_comp
    (fun x : QuarticRefinement S => F x.2.val.1.1 x.2.val.1.2 x.2.val.2 x.1.val.2),
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro P _
  simp [Fin.sum_univ_succ,quarticRefinementEquiv,quarticFlattenEquiv,flatFourEquiv,
    fourUnsort,unflattenQuartic,mkTernary,Equiv.symm,Equiv.trans,-Equiv.invFun_as_coe,add_assoc]

#print axioms quarticRefinementEquiv
#print axioms sum_quarticRefinement
#print axioms cubicRefinementEquiv
#print axioms sum_cubicRefinement
#print axioms orderedBinaryEquiv
#print axioms sum_orderedBinary
end Color.TreePartitionRefinement
