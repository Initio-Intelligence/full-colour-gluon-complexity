import GluonHardness.MedialNetwork
import GluonHardness.ChromaticExpansion
import GluonHardness.RibbonComponents
import GluonHardness.RibbonEuler
import GluonHardness.HardTensorRecovery

noncomputable section
namespace Color.MedialChromatic
open MedialNetwork

abbrev Vertex {m : ℕ} (σ : Equiv.Perm (Dart m)) :=
  Quotient (Equiv.Perm.SameCycle.setoid σ)

instance {m : ℕ} (σ : Equiv.Perm (Dart m)) : Fintype (Vertex σ) := Fintype.ofFinite _

def vertexCount {m : ℕ} (σ : Equiv.Perm (Dart m)) : ℕ := Fintype.card (Vertex σ)

def vertexEnumeration {m : ℕ} (σ : Equiv.Perm (Dart m)) : Vertex σ ≃ Fin (vertexCount σ) :=
  Fintype.equivFin _

def vertexOf {m : ℕ} (σ : Equiv.Perm (Dart m)) (d : Dart m) : Fin (vertexCount σ) :=
  vertexEnumeration σ (Quotient.mk _ d)

def primalGraph {m : ℕ} (σ : Equiv.Perm (Dart m)) :
    SubdivisionInterpolation.EdgeList (vertexCount σ) m where
  left i := vertexOf σ (i,0)
  right i := vertexOf σ (i,1)

theorem vertexOf_sameCycle {m : ℕ} (σ : Equiv.Perm (Dart m)) (x y : Dart m) :
    vertexOf σ x = vertexOf σ y ↔ σ.SameCycle x y := by
  unfold vertexOf
  rw [(vertexEnumeration σ).injective.eq_iff]
  exact Quotient.eq''

theorem vertexOf_rotation {m : ℕ} (σ : Equiv.Perm (Dart m)) (d : Dart m) :
    vertexOf σ (σ d) = vertexOf σ d := by
  apply (vertexOf_sameCycle σ _ _).mpr
  exact (Equiv.Perm.sameCycle_apply_right.mpr (Equiv.Perm.SameCycle.refl σ d)).symm

/-- The dart-derived primal graph contains no extra, unrepresented vertices. -/
theorem vertexOf_surjective {m : ℕ} (σ : Equiv.Perm (Dart m)) :
    Function.Surjective (vertexOf σ) := by
  intro v
  obtain ⟨q,hq⟩ := (vertexEnumeration σ).surjective v
  induction q using Quotient.inductionOn with
  | h d => exact ⟨d,hq⟩

#print axioms vertexOf_sameCycle
#print axioms vertexOf_surjective

def subsetState (m : ℕ) : Finset (Fin m) ≃ (Fin m → Bool) where
  toFun A i := decide (i ∈ A)
  invFun s := Finset.univ.filter (fun i => s i = true)
  left_inv A := by ext i; simp
  right_inv s := by funext i; simp

theorem cupCount_subsetState {m : ℕ} (A : Finset (Fin m)) :
    SmoothingNetwork.cupCount (subsetState m A) = A.card := by
  unfold SmoothingNetwork.cupCount
  congr 1
  ext i
  simp [subsetState]

open scoped BigOperators

theorem medial_subset_state_sum {m : ℕ} (σ : Equiv.Perm (Dart m)) :
    (medialWiring σ).network.evaluate (TensorNetwork.ofCurried GadgetSelection.hardTensor) =
      ∑ A : Finset (Fin m), (-1/8 : ℝ)^A.card *
        (8 : ℝ)^(boundaryCycleCount σ (subsetState m A)) := by
  rw [medial_state_sum, ← (subsetState m).sum_comp]
  simp only [cupCount_subsetState]

#print axioms medial_subset_state_sum

def dartToGraphComponent {m : ℕ} (σ : Equiv.Perm (Dart m)) (A : Finset (Fin m)) :
    RibbonEuler.Components σ A → ChromaticExpansion.Components (primalGraph σ) A :=
  Quot.lift (fun d => Quot.mk _ (vertexOf σ d)) (by
    intro x y hxy
    rcases hxy with rfl | ⟨i,hi,rfl,rfl⟩
    · exact congrArg (Quot.mk _) (vertexOf_rotation σ x).symm
    · exact Quot.sound ⟨i,hi,rfl,rfl⟩)

def vertexComponent {m : ℕ} (σ : Equiv.Perm (Dart m)) (A : Finset (Fin m)) :
    Vertex σ → RibbonEuler.Components σ A :=
  Quotient.lift (RibbonEuler.componentMk σ A) (RibbonEuler.sameCycle_component σ A)

def graphToDartComponent {m : ℕ} (σ : Equiv.Perm (Dart m)) (A : Finset (Fin m)) :
    ChromaticExpansion.Components (primalGraph σ) A → RibbonEuler.Components σ A :=
  Quot.lift (fun v => vertexComponent σ A ((vertexEnumeration σ).symm v)) (by
    intro x y ⟨i,hi,hx,hy⟩
    subst x
    subst y
    simp only [primalGraph, vertexOf, Equiv.symm_apply_apply]
    exact RibbonEuler.component_edge σ A i hi)

/-- Selected primal-vertex components are the actual dart connectivity classes. -/
def primalComponentsEquiv {m : ℕ} (σ : Equiv.Perm (Dart m)) (A : Finset (Fin m)) :
    RibbonEuler.Components σ A ≃ ChromaticExpansion.Components (primalGraph σ) A where
  toFun := dartToGraphComponent σ A
  invFun := graphToDartComponent σ A
  left_inv q := by
    induction q using Quot.ind with
    | mk d =>
      change vertexComponent σ A ((vertexEnumeration σ).symm (vertexEnumeration σ (Quotient.mk _ d))) = _
      rw [Equiv.symm_apply_apply]
      rfl
  right_inv q := by
    induction q using Quot.ind with
    | mk v =>
      obtain ⟨d,rfl⟩ := vertexOf_surjective σ v
      change dartToGraphComponent σ A
        (vertexComponent σ A ((vertexEnumeration σ).symm (vertexEnumeration σ (Quotient.mk _ d)))) = _
      rw [Equiv.symm_apply_apply]
      rfl

theorem primal_componentCount {m : ℕ} (σ : Equiv.Perm (Dart m)) (A : Finset (Fin m)) :
    ChromaticExpansion.componentCount (primalGraph σ) A = RibbonEuler.componentCount σ A :=
  (Fintype.card_congr (primalComponentsEquiv σ A)).symm

#print axioms primalComponentsEquiv
#print axioms primal_componentCount

theorem state_weight_of_euler (a b n k : ℕ) (h : (b : ℤ) = 2*k+a-n) :
    (-1/8 : ℝ)^a * (8 : ℝ)^b = ((-1 : ℝ)^a * (64 : ℝ)^k) / (8 : ℝ)^n := by
  have he : b+n = 2*k+a := by omega
  have hp : (8 : ℝ)^b * (8 : ℝ)^n = (64 : ℝ)^k * (8 : ℝ)^a := by
    rw [← pow_add, he, pow_add, pow_mul]
    norm_num
  rw [div_pow, div_mul_eq_mul_div]
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  calc
    (-1 : ℝ)^a * 8^b * 8^n = (-1 : ℝ)^a * (8^b * 8^n) := by ring
    _ = (-1 : ℝ)^a * (64^k * 8^a) := by rw [hp]
    _ = _ := by ring

#print axioms state_weight_of_euler

/-- The full genus-zero Euler condition implies the chromatic identity for
the actual medial tensor network. All subset Euler identities are derived. -/
theorem medial_chromatic {m : ℕ} (σ : Equiv.Perm (Dart m))
    (hfull : (RibbonEuler.vertexCycleCount σ : ℤ) - m +
      boundaryCycleCount σ (RibbonEuler.selected Finset.univ) =
        2 * RibbonEuler.componentCount σ Finset.univ) :
    (medialWiring σ).network.evaluate (TensorNetwork.ofCurried GadgetSelection.hardTensor) =
      (SubdivisionInterpolation.properColoringCount (primalGraph σ) : ℝ) / (8 : ℝ)^(vertexCount σ) := by
  rw [medial_subset_state_sum]
  have hc : (SubdivisionInterpolation.properColoringCount (primalGraph σ) : ℝ) =
      ∑ A : Finset (Fin m), (-1 : ℝ)^A.card * (64 : ℝ)^ChromaticExpansion.componentCount (primalGraph σ) A := by
    exact_mod_cast ChromaticExpansion.properColoringCount_subset_expansion_int (primalGraph σ)
  rw [hc, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro A _
  apply state_weight_of_euler
  rw [primal_componentCount]
  exact RibbonEuler.subset_euler σ hfull A

/-- An integer identity avoids any assumption that the tensor value is nonzero. -/
theorem medial_integer_chromatic {m : ℕ} (σ : Equiv.Perm (Dart m))
    (hfull : (RibbonEuler.vertexCycleCount σ : ℤ) - m +
      boundaryCycleCount σ (RibbonEuler.selected Finset.univ) =
        2 * RibbonEuler.componentCount σ Finset.univ) :
    (8 : ℤ)^(vertexCount σ) * (medialWiring σ).network.evaluate GadgetSelection.hardInteger =
      (8 : ℤ)^m * SubdivisionInterpolation.properColoringCount (primalGraph σ) := by
  have h := medial_chromatic σ hfull
  rw [GadgetSelection.hardTensor_lattice] at h
  have h' := (div_eq_div_iff (show (8 : ℝ)^m ≠ 0 by positivity)
    (show (8 : ℝ)^(vertexCount σ) ≠ 0 by positivity)).mp h
  have hr : (8 : ℝ)^(vertexCount σ) *
      (((medialWiring σ).network.evaluate GadgetSelection.hardInteger : ℤ) : ℝ) =
      (8 : ℝ)^m * (SubdivisionInterpolation.properColoringCount (primalGraph σ) : ℝ) := by
    nlinarith [h']
  exact_mod_cast hr

#print axioms medial_chromatic
#print axioms medial_integer_chromatic
end Color.MedialChromatic
