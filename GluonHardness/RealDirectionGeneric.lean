import GluonHardness.RealSliceCurrent
import GluonHardness.MultiSoftRecoil
import GluonHardness.TreeChannelClassification

/-! Positivity discharges all generic channel conditions for the actual seed directions. -/
noncomputable section
namespace Color.RealDirectionGeneric
open FourGluonSeed TreeAmplitudeModel TreePartitions TreeChannelClassification
open scoped BigOperators
attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three

def realDirection (z : ℂ) : R4 := ![1+z.re^2+z.im^2,2*z.re,2*z.im,1-z.re^2-z.im^2]

theorem realDirection_complexify (z : ℂ) :
    SoftVertexLemma.complexify (realDirection z) = SoftCurrentKernel.direction z (star z) := by
  rw [RealSliceCoordinates.real_direction]
  ext μ
  fin_cases μ <;> simp [realDirection,SoftVertexLemma.complexify,
    PolarizationKernel.stereographicDirection,PolarizationKernel.energy]

theorem realDirection_dot (z w : ℂ) :
    dot (realDirection z) (realDirection w) = 2*((z.re-w.re)^2+(z.im-w.im)^2) := by
  simp [realDirection,dot]
  ring

theorem realDirection_null (z : ℂ) : dot (realDirection z) (realDirection z) = 0 := by
  simp [realDirection_dot]

theorem realDirection_future (z : ℂ) : 0 < realDirection z 0 := by
  simp only [realDirection, Matrix.cons_val_zero]
  positivity

theorem realDirection_dot_nonneg (z w : ℂ) : 0 ≤ dot (realDirection z) (realDirection w) := by
  rw [realDirection_dot]
  positivity

theorem realDirection_dot_pos (z w : ℂ) (hne : z ≠ w) : 0 < dot (realDirection z) (realDirection w) := by
  rw [realDirection_dot]
  have hh : z.re ≠ w.re ∨ z.im ≠ w.im := by
    by_contra h
    push_neg at h
    exact hne (Complex.ext h.1 h.2)
  rcases hh with h | h
  · have hs := sq_pos_of_ne_zero (sub_ne_zero.mpr h)
    nlinarith [sq_nonneg (z.im-w.im)]
  · have hs := sq_pos_of_ne_zero (sub_ne_zero.mpr h)
    nlinarith [sq_nonneg (z.re-w.re)]

theorem dot_finset_sum_right {ι : Type*} (A : R4) (s : Finset ι) (B : ι → R4) :
    dot A (∑ i ∈ s, B i) = ∑ i ∈ s, dot A (B i) := by
  simp only [dot, Finset.sum_apply, Finset.mul_sum, Finset.sum_sub_distrib]

theorem dot_finset_sum_left {ι : Type*} (s : Finset ι) (A : ι → R4) (B : R4) :
    dot (∑ i ∈ s, A i) B = ∑ i ∈ s, dot (A i) B := by
  rw [dot_comm, dot_finset_sum_right]
  simp_rw [dot_comm B]

theorem direction_sum_square_pos {ι : Type*} (s : Finset ι) (Z : ι → ℂ)
    (hZ : Function.Injective Z) (hs : 2 ≤ s.card) :
    0 < dot (∑ i ∈ s, realDirection (Z i)) (∑ i ∈ s, realDirection (Z i)) := by
  rw [dot_finset_sum_left]
  simp_rw [dot_finset_sum_right]
  obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp (by omega : 1 < s.card)
  apply Finset.sum_pos'
  · intro i _
    exact Finset.sum_nonneg (fun j _ => realDirection_dot_nonneg _ _)
  · refine ⟨a,ha,?_⟩
    apply Finset.sum_pos'
    · exact fun j _ => realDirection_dot_nonneg _ _
    · exact ⟨b,hb,realDirection_dot_pos _ _ (fun he => hab (hZ he))⟩

def hardLabel (m : ℕ) (i : Fin 4) : Fin (4+m) := finSumFinEquiv (.inl i)
def softLabel (m : ℕ) (i : Fin m) : Fin (4+m) := finSumFinEquiv (.inr i)
def hardSet (m : ℕ) : Finset (Fin (4+m)) := Finset.univ.image (hardLabel m)

theorem hardLabel_injective (m : ℕ) : Function.Injective (hardLabel m) := by
  intro i j h
  exact Sum.inl.inj (finSumFinEquiv.injective h)

theorem hardSet_card (m : ℕ) : (hardSet m).card = 4 := by
  rw [hardSet, Finset.card_image_of_injective _ (hardLabel_injective m)]
  simp

theorem mem_hardSet {m : ℕ} {i : Fin (4+m)} : i ∈ hardSet m ↔ ∃ a, hardLabel m a = i := by
  simp [hardSet]

theorem hard_direction (a : Fin 4) :
    realDirection (SeedAngularCurrent.hardZ a) =
      (if a.val < 2 then (-2 : ℝ) else 2) • momentum a := by
  ext μ
  fin_cases a <;> fin_cases μ <;> norm_num [realDirection,SeedAngularCurrent.hardZ,momentum]

theorem hard_pair_nonzero (a b : Fin 4) (hab : a ≠ b) :
    dot (momentum a+momentum b) (momentum a+momentum b) ≠ 0 := by
  fin_cases a <;> fin_cases b <;> first | exact (hab rfl).elim | norm_num [momentum,dot]

theorem full_zero_hard (m : ℕ) (q : Fin m → R4) (a : Fin 4) :
    MultiSoftRecoil.fullMomenta q 0 (hardLabel m a) = momentum a := by
  simpa [MultiSoftRecoil.fullMomenta,hardLabel] using MultiSoftRecoil.seed_at_zero q a

theorem genericChannels (m : ℕ) (Z : Fin (4+m) → ℂ) (hZ : Function.Injective Z)
    (hh : ∀ a : Fin 4, Z (hardLabel m a) = SeedAngularCurrent.hardZ a) :
    GenericChannels (MultiSoftRecoil.fullMomenta (fun j => realDirection (Z (softLabel m j))) 0)
      (fun i => realDirection (Z i)) (hardSet m) := by
  constructor
  · intro B _ hB
    exact ne_of_gt (direction_sum_square_pos B Z hZ hB)
  · intro i hi B hB hne
    obtain ⟨a,rfl⟩ := mem_hardSet.mp hi
    rw [full_zero_hard]
    have hpos : 0 < dot (realDirection (SeedAngularCurrent.hardZ a))
        (subsetMomentum (fun i => realDirection (Z i)) B) := by
      rw [subsetMomentum, dot_finset_sum_right]
      apply Finset.sum_pos
      · intro j hj
        apply realDirection_dot_pos
        rw [← hh a]
        intro he
        have hij := hZ he
        have hnj := Finset.mem_compl.mp (hB hj)
        exact hnj (hij ▸ mem_hardSet.mpr ⟨a,rfl⟩)
      · exact hne
    rw [hard_direction, TreeSoftRecoil.dot_smul_left] at hpos
    intro hz
    rw [hz, mul_zero] at hpos
    exact (lt_irrefl 0) hpos
  · intro B hB h2 hle
    rw [hardSet_card] at hle
    have hcard : B.card = 2 := by omega
    obtain ⟨i,j,hij,rfl⟩ := Finset.card_eq_two.mp hcard
    obtain ⟨a,ha⟩ := mem_hardSet.mp (hB (show i ∈ {i,j} by simp))
    obtain ⟨b,hb⟩ := mem_hardSet.mp (hB (show j ∈ {i,j} by simp))
    subst i
    subst j
    have hab : a ≠ b := by intro he; subst b; exact hij rfl
    simp only [subsetMomentum, Finset.sum_pair hij, full_zero_hard]
    exact hard_pair_nonzero a b hab

#print axioms direction_sum_square_pos
#print axioms genericChannels
end Color.RealDirectionGeneric
