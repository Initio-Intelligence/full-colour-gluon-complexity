import GluonHardness.RibbonComponents
import GluonHardness.PermutationCycles
import Mathlib.Data.Finset.Interval

noncomputable section
namespace Color.RibbonEuler
open MedialNetwork
open CombinatorialMap.EdgeInsertion
open scoped BigOperators
variable {m : ℕ}

theorem component_edgeSwitch (σ : Equiv.Perm (Dart m)) (A : Finset (Fin m)) (d : Dart m) :
    componentMk σ A d = componentMk σ A (edgeSwitch (selected A) d) := by
  rcases d with ⟨i,s⟩
  by_cases hi : i ∈ A
  · fin_cases s
    · simpa [edgeSwitch, selected, hi] using component_edge σ A i hi
    · simpa [edgeSwitch, selected, hi] using (component_edge σ A i hi).symm
  · simp [edgeSwitch, selected, hi]

theorem component_boundary (σ : Equiv.Perm (Dart m)) (A : Finset (Fin m)) (d : Dart m) :
    componentMk σ A d = componentMk σ A (boundaryPermutation σ (selected A) d) := by
  have hr := component_rotation σ A (σ.symm (edgeSwitch (selected A) d))
  rw [Equiv.apply_symm_apply] at hr
  exact (component_edgeSwitch σ A d).trans hr.symm

theorem boundarySameCycle_component (σ : Equiv.Perm (Dart m)) (A : Finset (Fin m))
    (x y : Dart m) (h : (boundaryPermutation σ (selected A)).SameCycle x y) :
    componentMk σ A x = componentMk σ A y := by
  obtain ⟨n,rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact ih.trans (component_boundary σ A _)

theorem boundary_insert (σ : Equiv.Perm (Dart m)) (A : Finset (Fin m)) (i : Fin m)
    (hi : i ∉ A) :
    boundaryPermutation σ (selected (insert i A)) =
      boundaryPermutation σ (selected A) * Equiv.swap (i,0) (i,1) := by
  apply Equiv.ext
  intro d
  rcases d with ⟨j,s⟩
  by_cases hj : j = i
  · subst j
    fin_cases s <;> simp [boundaryPermutation, edgeSwitch, selected, hi]
  · have h0 : (j,s) ≠ (i,(0 : Fin 2)) := by simp [hj]
    have h1 : (j,s) ≠ (i,(1 : Fin 2)) := by simp [hj]
    simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h0 h1,
      boundaryPermutation, edgeSwitch, selected, hj]

theorem boundary_empty (σ : Equiv.Perm (Dart m)) :
    boundaryPermutation σ (selected ∅) = σ⁻¹ := by
  apply Equiv.ext
  intro d
  simp [boundaryPermutation, edgeSwitch, selected]

theorem boundaryCycleCount_empty (σ : Equiv.Perm (Dart m)) :
    boundaryCycleCount σ (selected ∅) = vertexCycleCount σ := by
  have he : Equiv.Perm.SameCycle.setoid σ⁻¹ = Equiv.Perm.SameCycle.setoid σ := by
    ext x y
    exact Equiv.Perm.sameCycle_inv
  unfold boundaryCycleCount BoundaryCycles vertexCycleCount VertexCycles
  simp only [← Nat.card_eq_fintype_card]
  rw [boundary_empty, he]

theorem boundaryCount_insert_eq_or (σ : Equiv.Perm (Dart m)) (A : Finset (Fin m))
    (i : Fin m) (hi : i ∉ A) :
    boundaryCycleCount σ (selected (insert i A)) = boundaryCycleCount σ (selected A) + 1 ∨
      boundaryCycleCount σ (selected A) = boundaryCycleCount σ (selected (insert i A)) + 1 := by
  change orbitCount (boundaryPermutation σ (selected (insert i A))) =
      orbitCount (boundaryPermutation σ (selected A)) + 1 ∨
      orbitCount (boundaryPermutation σ (selected A)) =
      orbitCount (boundaryPermutation σ (selected (insert i A))) + 1
  rw [boundary_insert σ A i hi, Equiv.mul_swap_eq_swap_mul]
  apply orbitCount_swap_mul_eq_or
  exact (boundaryPermutation σ (selected A)).injective.ne (by simp)

theorem boundaryCount_insert_of_different (σ : Equiv.Perm (Dart m)) (A : Finset (Fin m))
    (i : Fin m) (hi : i ∉ A)
    (hd : componentMk σ A (i,0) ≠ componentMk σ A (i,1)) :
    boundaryCycleCount σ (selected A) = boundaryCycleCount σ (selected (insert i A)) + 1 := by
  change orbitCount (boundaryPermutation σ (selected A)) =
      orbitCount (boundaryPermutation σ (selected (insert i A))) + 1
  rw [boundary_insert σ A i hi, Equiv.mul_swap_eq_swap_mul]
  apply orbitCount_swap_mul_of_not_sameCycle
  · exact (boundaryPermutation σ (selected A)).injective.ne (by simp)
  · intro h
    have hh : (boundaryPermutation σ (selected A)).SameCycle (i,0) (i,1) := by
      simpa only [Equiv.Perm.sameCycle_apply_left, Equiv.Perm.sameCycle_apply_right] using h
    exact hd (boundarySameCycle_component σ A _ _ hh)

/-- Twice the genus defect, defined from actual quotient and boundary counts. -/
def defect (σ : Equiv.Perm (Dart m)) (A : Finset (Fin m)) : ℤ :=
  2 * (componentCount σ A : ℤ) + A.card - vertexCycleCount σ - boundaryCycleCount σ (selected A)

theorem defect_empty (σ : Equiv.Perm (Dart m)) : defect σ ∅ = 0 := by
  simp [defect, componentCount_empty, boundaryCycleCount_empty]
  ring

/-- Adding an edge never decreases the actual genus defect. -/
theorem defect_le_insert (σ : Equiv.Perm (Dart m)) (A : Finset (Fin m)) (i : Fin m) :
    defect σ A ≤ defect σ (insert i A) := by
  by_cases hi : i ∈ A
  · rw [Finset.insert_eq_of_mem hi]
  · have hc := componentCount_le_insert_add_one σ A i
    have he := Finset.card_insert_of_notMem hi
    by_cases hs : componentMk σ A (i,0) = componentMk σ A (i,1)
    · have hk := componentCount_insert_of_same σ A i hs
      have hb := boundaryCount_insert_eq_or σ A i hi
      unfold defect
      omega
    · have hb := boundaryCount_insert_of_different σ A i hi hs
      unfold defect
      omega

theorem defect_monotone (σ : Equiv.Perm (Dart m)) : Monotone (defect σ) :=
  Finset.monotone_iff_forall_le_insert.mpr (fun A i _ => defect_le_insert σ A i)

theorem defect_nonneg (σ : Equiv.Perm (Dart m)) (A : Finset (Fin m)) : 0 ≤ defect σ A := by
  have h := defect_monotone σ (Finset.empty_subset A)
  simpa only [defect_empty] using h

/-- Full-map genus zero forces genus zero for every selected spanning ribbon subgraph.
The only Euler hypothesis concerns the full map. The subset identity is derived. -/
theorem subset_euler (σ : Equiv.Perm (Dart m))
    (hfull : (vertexCycleCount σ : ℤ) - m + boundaryCycleCount σ (selected Finset.univ) =
      2 * componentCount σ Finset.univ) (A : Finset (Fin m)) :
    (boundaryCycleCount σ (selected A) : ℤ) =
      2 * componentCount σ A + A.card - vertexCycleCount σ := by
  have hz : defect σ Finset.univ = 0 := by
    unfold defect
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  have hlo := defect_nonneg σ A
  have hhi := defect_monotone σ (Finset.subset_univ A)
  rw [hz] at hhi
  unfold defect at hlo hhi
  omega

#print axioms boundarySameCycle_component
#print axioms boundaryCount_insert_eq_or
#print axioms boundaryCount_insert_of_different
#print axioms defect_le_insert
#print axioms defect_nonneg
#print axioms subset_euler
end Color.RibbonEuler
