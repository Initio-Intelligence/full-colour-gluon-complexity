import GluonHardness.OrderedTreeConvolution
import GluonHardness.ColoredArrayConvolution

/-! Identify the executable scalar transform with the ordered nonempty cuts of the
physical current recursion. The second convolution splits the first child once more. -/
noncomputable section
namespace Color.OrderedArrayCuts
open TreePartitionRefinement ColoredRankedConvolution ColoredArrayConvolution ColoredTransformTable
variable {m q : ℕ} {R : Type} [CommRing R]
abbrev SetOfLegs (m : ℕ) := Finset (Fin m)

private def eligible (S A : SetOfLegs m) := A.Nonempty ∧ (S \ A).Nonempty
private instance (S A : SetOfLegs m) : Decidable (eligible S A) := by unfold eligible; infer_instance

private def childEquiv (S : SetOfLegs m) : OrderedBinaryPartition S ≃
    ↥(S.powerset.filter (eligible S)) where
  toFun P := ⟨P.val.1,by
    rcases P with ⟨⟨A,B⟩,ha,hb,hd,rfl⟩
    have h : (A ∪ B) \ A = B := by ext i; have hi : i∈A → i∉B := fun h => Finset.disjoint_left.mp hd h; simp; tauto
    simp [eligible,ha,hb,h]⟩
  invFun A := ⟨(A.val,S \ A.val), (Finset.mem_filter.mp A.property).2.1,
    (Finset.mem_filter.mp A.property).2.2, Finset.disjoint_sdiff,
    Finset.union_sdiff_of_subset (Finset.mem_powerset.mp (Finset.mem_filter.mp A.property).1)⟩
  left_inv P := by
    rcases P with ⟨⟨A,B⟩,ha,hb,hd,rfl⟩
    apply Subtype.ext
    change (A, (A ∪ B) \ A) = (A,B)
    congr 1
    ext i
    have hi : i∈A → i∉B := fun h => Finset.disjoint_left.mp hd h
    simp
    tauto
  right_inv _ := rfl

theorem sum_ordered_cuts {V : Type*} [AddCommMonoid V] (S : SetOfLegs m)
    (F : SetOfLegs m → SetOfLegs m → V) (h₁ : ∀ B, F ∅ B = 0) (h₂ : ∀ A, F A ∅ = 0) :
    (∑ A ∈ S.powerset, F A (S \ A)) = ∑ P : OrderedBinaryPartition S, F P.val.1 P.val.2 := by
  calc
    _ = ∑ A ∈ S.powerset.filter (eligible S), F A (S \ A) := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro A ha hn
      by_cases hA : A.Nonempty
      · have h : ¬ (S \ A).Nonempty := fun h => hn (Finset.mem_filter.mpr ⟨ha,hA,h⟩)
        rw [Finset.not_nonempty_iff_eq_empty.mp h,h₂]
      · rw [Finset.not_nonempty_iff_eq_empty.mp hA,h₁]
    _ = _ := by
      rw [← Finset.sum_attach]
      exact ((childEquiv S).symm.sum_comp (fun P => F P.val.1 P.val.2))

theorem support_restriction (x : Word q m) {s : SetOfLegs m} (hs : s ⊆ support x) :
    support (restrict x s) = s := by
  ext i
  by_cases h : i∈s
  · have hi := hs h; simpa [support,restrict,h] using hi
  · simp [support,restrict,h]

theorem nested_restriction (x : Word q m) {a s : SetOfLegs m} (h : a ⊆ s) :
    restrict (restrict x s) a = restrict x a := by
  funext i
  by_cases ha : i∈a <;> simp [restrict,ha,show i∈a → i∈s from fun hi => h hi]

def projected (t : Table R q m) (x : Word q m) (s : SetOfLegs m) : R :=
  read m t (restrict x s)

def NonemptyTable (t : Table R q m) : Prop := read m t (fun _ => none) = 0

@[simp] private theorem restrict_empty (x : Word q m) : restrict x ∅ = fun _ => none := by
  funext i
  simp [ColoredRankedConvolution.restrict]

private theorem projected_empty (t : Table R q m) (ht : NonemptyTable t) (x : Word q m) :
    projected t x ∅ = 0 := by simpa only [projected,restrict_empty,NonemptyTable] using ht

theorem binary_cut (a b : Table R q m) (ha : NonemptyTable a) (hb : NonemptyTable b)
    (x : Word q m) {s : SetOfLegs m} (hs : s ⊆ support x) :
    projected (convolution a b).result x s =
      ∑ P : OrderedBinaryPartition s, projected a x P.val.1 * projected b x P.val.2 := by
  unfold projected
  rw [convolution_correct, support_restriction _ hs]
  calc
    _ = ∑ t ∈ s.powerset, projected a x t * projected b x (s \ t) := by
      apply Finset.sum_congr rfl
      intro t ht
      rw [nested_restriction _ (Finset.mem_powerset.mp ht),
        nested_restriction _ (show s \ t ⊆ s from Finset.sdiff_subset)]
      rfl
    _ = _ := sum_ordered_cuts s (fun A B => projected a x A * projected b x B)
      (fun B => by rw [projected_empty _ ha,zero_mul]) (fun A => by rw [projected_empty _ hb,mul_zero])

theorem convolution_empty (a b : Table R q m) (ha : NonemptyTable a) :
    NonemptyTable (convolution a b).result := by
  unfold NonemptyTable at *
  rw [convolution_correct]
  simp [support,ha]

theorem ternary_cut (a b c : Table R q m) (ha : NonemptyTable a)
    (hb : NonemptyTable b) (hc : NonemptyTable c) (x : Word q m)
    {s : SetOfLegs m} (hs : s ⊆ support x) :
    projected (convolution (convolution a b).result c).result x s =
      ∑ P : OrderedBinaryPartition s, ∑ Q : OrderedBinaryPartition P.val.1,
        projected a x Q.val.1 * projected b x Q.val.2 * projected c x P.val.2 := by
  rw [binary_cut _ _ (convolution_empty a b ha) hc _ hs]
  apply Finset.sum_congr rfl
  intro P _
  have hP : P.val.1 ⊆ s := Finset.subset_union_left.trans (le_of_eq P.property.2.2.2)
  rw [binary_cut _ _ ha hb _ (hP.trans hs), Finset.sum_mul]

end Color.OrderedArrayCuts
