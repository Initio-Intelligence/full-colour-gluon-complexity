import GluonHardness.PhysicalPolarizationCompleteness
import GluonHardness.TreeInclusiveObservable

/-! Basis independence of the literal all-leg, all-color physical observable. -/
noncomputable section
namespace Color.TreeInclusiveBasis
open FourGluonSeed TreeAmplitudeModel TreeWardTheorem TreeRootIndependence
open PhysicalPolarizationCompleteness TreeInclusiveObservable
open scoped BigOperators

def PhysicalBasis {n : ℕ} (p : Fin n → R4) (e : Fin n → Fin 2 → R4) : Prop :=
  ∀ i, (∀ a, dot (p i) (e i a) = 0) ∧
    (∀ a b, dot (e i a) (e i b) = -(if a=b then 1 else 0))

def extendLabels {n : ℕ} (i : Fin n) (g : {j : Fin n // j ≠ i} → Fin 2) : Fin n → Fin 2 :=
  fun j => if h : j=i then 0 else g ⟨j,h⟩

theorem sum_labels_split {n : ℕ} (i : Fin n) (F : (Fin n → Fin 2) → ℂ) :
    (∑ h, F h) = ∑ g : {j : Fin n // j ≠ i} → Fin 2,
      ∑ a : Fin 2, F (Function.update (extendLabels i g) i a) := by
  rw [← (Equiv.funSplitAt i (Fin 2)).symm.sum_comp F,Fintype.sum_prod_type,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro g _
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  ext j
  by_cases hj : j=i
  · subst j
    simp [Equiv.funSplitAt,Equiv.piSplitAt]
  · simp [Equiv.funSplitAt,Equiv.piSplitAt,extendLabels,hj]

theorem select_update {n : ℕ} (e : Fin n → Fin 2 → R4) (h : Fin n → Fin 2)
    (i : Fin n) (a : Fin 2) :
    (fun j => e j (Function.update h i a j)) = Function.update (fun j => e j (h j)) i (e i a) := by
  ext j μ
  by_cases hj : j=i
  · subst j; simp
  · simp [hj]

theorem select_update_basis {n : ℕ} (e : Fin n → Fin 2 → R4) (h : Fin n → Fin 2)
    (i : Fin n) (f : Fin 2 → R4) (a : Fin 2) :
    (fun j => Function.update e i f j (Function.update h i a j)) =
      Function.update (fun j => e j (h j)) i (f a) := by
  ext j μ
  by_cases hj : j=i
  · subst j; simp
  · simp [hj]

theorem inclusive_update_basis {n : ℕ} (p : Fin n → R4) (e : Fin n → Fin 2 → R4)
    (root i : Fin n) (hcons : (∑ k, p k) = 0) (hp : ∀ k, dot (p k) (p k) = 0)
    (hne : p i ≠ 0) (hP : InternalChannelsRegular p (Finset.univ.erase i))
    (he : PhysicalBasis p e) (f : Fin 2 → R4) (hf : ∀ a, dot (p i) (f a) = 0)
    (hof : ∀ a b, dot (f a) (f b) = -(if a=b then 1 else 0)) :
    inclusive p (Function.update e i f) root = inclusive p e root := by
  unfold inclusive
  rw [sum_labels_split i,sum_labels_split i]
  apply Finset.sum_congr rfl
  intro g _
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  simp_rw [select_update_basis,select_update]
  have h := supported_leg_basis_independent p (fun j => e j (extendLabels i g j)) c c
    Finset.univ root i (Finset.mem_univ _) (Finset.mem_univ _)
    (by simpa using hcons) (fun k _ => hp k) hne
    (fun k _ _ => (he k).1 _) hP f (e i) hf (he i).1 hof (he i).2
  simpa only [supportedAmplitude,Finset.card_univ,Fintype.card_fin,amplitude] using h

theorem physicalBasis_update {n : ℕ} (p : Fin n → R4) (e : Fin n → Fin 2 → R4)
    (he : PhysicalBasis p e) (i : Fin n) (f : Fin 2 → R4)
    (hf : ∀ a, dot (p i) (f a) = 0)
    (hof : ∀ a b, dot (f a) (f b) = -(if a=b then 1 else 0)) :
    PhysicalBasis p (Function.update e i f) := by
  intro j
  by_cases hj : j=i
  · subst j; simpa using And.intro hf hof
  · simpa [Function.update_of_ne hj] using he j

/-- All real physical polarization bases give the same literal inclusive sum. -/
theorem inclusive_basis_independent {n : ℕ} (p : Fin n → R4)
    (e f : Fin n → Fin 2 → R4) (root : Fin n)
    (hcons : (∑ k, p k) = 0) (hp : ∀ k, dot (p k) (p k) = 0)
    (hne : ∀ k, p k ≠ 0) (hP : ∀ k, InternalChannelsRegular p (Finset.univ.erase k))
    (he : PhysicalBasis p e) (hf : PhysicalBasis p f) : inclusive p e root = inclusive p f root := by
  let mix (s : Finset (Fin n)) : Fin n → Fin 2 → R4 := fun i => if i ∈ s then f i else e i
  have hm (s : Finset (Fin n)) : PhysicalBasis p (mix s) := by
    intro i
    by_cases hi : i ∈ s
    · simpa [mix,hi] using hf i
    · simpa [mix,hi] using he i
  have hs (s : Finset (Fin n)) : inclusive p (mix s) root = inclusive p e root := by
    induction s using Finset.induction_on with
    | empty => simp [mix]
    | @insert i s hi ih =>
      have hu : mix (insert i s) = Function.update (mix s) i (f i) := by
        ext j a μ
        by_cases hji : j=i
        · subst j; simp [mix]
        · simp [mix,hji]
      rw [hu,inclusive_update_basis p (mix s) root i hcons hp (hne i) (hP i) (hm s)
        (f i) (hf i).1 (hf i).2]
      exact ih
  simpa [mix] using (hs Finset.univ).symm

/-- The real nonnegative all-color/all-polarization observable is basis independent. -/
theorem squaredNorm_basis_independent {n : ℕ} (p : Fin n → R4)
    (e f : Fin n → Fin 2 → R4) (root : Fin n)
    (hcons : (∑ k, p k) = 0) (hp : ∀ k, dot (p k) (p k) = 0)
    (hne : ∀ k, p k ≠ 0) (hP : ∀ k, InternalChannelsRegular p (Finset.univ.erase k))
    (he : PhysicalBasis p e) (hf : PhysicalBasis p f) : squaredNorm p e root = squaredNorm p f root := by
  apply Complex.ofReal_injective
  rw [squaredNorm_eq_inclusive,squaredNorm_eq_inclusive]
  exact inclusive_basis_independent p e f root hcons hp hne hP he hf

#print axioms sum_labels_split
#print axioms inclusive_update_basis
#print axioms inclusive_basis_independent
#print axioms squaredNorm_basis_independent
end Color.TreeInclusiveBasis
