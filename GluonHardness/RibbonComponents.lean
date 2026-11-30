import GluonHardness.MedialNetwork
import GluonHardness.ChromaticExpansion

/-! Actual connectivity quotients for a dart rotation and selected edges. -/
noncomputable section
namespace Color.RibbonEuler
open MedialNetwork
open scoped BigOperators
variable {m : ℕ}

def selected (A : Finset (Fin m)) : Fin m → Bool := fun i => decide (i ∈ A)

/-- Vertex-rotation steps and actual selected endpoint identifications. -/
def componentRelation (σ : Equiv.Perm (Dart m)) (A : Finset (Fin m)) (x y : Dart m) : Prop :=
  y = σ x ∨ ∃ i ∈ A, x = (i,0) ∧ y = (i,1)

abbrev Components (σ : Equiv.Perm (Dart m)) (A : Finset (Fin m)) :=
  Quot (componentRelation σ A)
instance (σ : Equiv.Perm (Dart m)) (A : Finset (Fin m)) : Fintype (Components σ A) :=
  Fintype.ofFinite _

def componentCount (σ : Equiv.Perm (Dart m)) (A : Finset (Fin m)) : ℕ :=
  Fintype.card (Components σ A)

def componentMk (σ : Equiv.Perm (Dart m)) (A : Finset (Fin m)) (d : Dart m) : Components σ A :=
  Quot.mk _ d

theorem component_rotation (σ : Equiv.Perm (Dart m)) (A : Finset (Fin m)) (d : Dart m) :
    componentMk σ A d = componentMk σ A (σ d) := Quot.sound (Or.inl rfl)

theorem component_edge (σ : Equiv.Perm (Dart m)) (A : Finset (Fin m)) (i : Fin m) (hi : i ∈ A) :
    componentMk σ A (i,0) = componentMk σ A (i,1) := Quot.sound (Or.inr ⟨i,hi,rfl,rfl⟩)

theorem componentRelation_mono (σ : Equiv.Perm (Dart m)) {A B : Finset (Fin m)} (h : A ⊆ B)
    {x y : Dart m} (hxy : componentRelation σ A x y) : componentRelation σ B x y := by
  rcases hxy with hxy | ⟨i,hi,hx,hy⟩
  · exact Or.inl hxy
  · exact Or.inr ⟨i,h hi,hx,hy⟩

def componentMap (σ : Equiv.Perm (Dart m)) {A B : Finset (Fin m)} (h : A ⊆ B) :
    Components σ A → Components σ B :=
  Quot.lift (componentMk σ B) (fun _ _ hxy => Quot.sound (componentRelation_mono σ h hxy))

theorem componentMap_surjective (σ : Equiv.Perm (Dart m)) {A B : Finset (Fin m)} (h : A ⊆ B) :
    Function.Surjective (componentMap σ h) := by
  intro q
  induction q using Quot.ind with
  | mk d => exact ⟨componentMk σ A d,rfl⟩

/-- Collapse precisely the first endpoint class into the second endpoint class. -/
def collapse (σ : Equiv.Perm (Dart m)) (A : Finset (Fin m)) (i : Fin m)
    (q : Components σ A) : Components σ A := by
  classical
  exact if q = componentMk σ A (i,0) then componentMk σ A (i,1) else q

theorem collapse_endpoints (σ : Equiv.Perm (Dart m)) (A : Finset (Fin m)) (i : Fin m) :
    collapse σ A i (componentMk σ A (i,0)) = collapse σ A i (componentMk σ A (i,1)) := by
  classical
  simp [collapse]

def collapsedComponent (σ : Equiv.Perm (Dart m)) (A : Finset (Fin m)) (i : Fin m) :
    Components σ (insert i A) → Components σ A :=
  Quot.lift (fun d => collapse σ A i (componentMk σ A d)) (by
    intro x y hxy
    rcases hxy with rfl | ⟨j,hj,rfl,rfl⟩
    · exact congrArg (collapse σ A i) (component_rotation σ A x)
    · rcases Finset.mem_insert.mp hj with rfl | hj
      · exact collapse_endpoints σ A j
      · exact congrArg (collapse σ A i) (component_edge σ A j hj))

theorem collapsedComponent_map (σ : Equiv.Perm (Dart m)) (A : Finset (Fin m)) (i : Fin m)
    (q : Components σ A) :
    collapsedComponent σ A i (componentMap σ (Finset.subset_insert i A) q) = collapse σ A i q := by
  induction q using Quot.ind with
  | mk d => rfl

/-- One edge identification can remove at most one actual component. -/
theorem componentCount_le_insert_add_one (σ : Equiv.Perm (Dart m)) (A : Finset (Fin m))
    (i : Fin m) : componentCount σ A ≤ componentCount σ (insert i A) + 1 := by
  classical
  let f : Components σ A → Components σ (insert i A) ⊕ Unit := fun q =>
    if q = componentMk σ A (i,0) then Sum.inr () else Sum.inl (componentMap σ (Finset.subset_insert i A) q)
  have hf : Function.Injective f := by
    intro x y hxy
    by_cases hx : x = componentMk σ A (i,0)
    · by_cases hy : y = componentMk σ A (i,0)
      · exact hx.trans hy.symm
      · simp [f,hx,hy] at hxy
    · by_cases hy : y = componentMk σ A (i,0)
      · simp [f,hx,hy] at hxy
      · have hm : componentMap σ (Finset.subset_insert i A) x =
            componentMap σ (Finset.subset_insert i A) y := by simpa [f,hx,hy] using hxy
        have hc := congrArg (collapsedComponent σ A i) hm
        simpa only [collapsedComponent_map, collapse, if_neg hx, if_neg hy] using hc
  simpa [componentCount, Fintype.card_sum] using Fintype.card_le_of_injective f hf

theorem componentCount_insert_of_same (σ : Equiv.Perm (Dart m)) (A : Finset (Fin m)) (i : Fin m)
    (h : componentMk σ A (i,0) = componentMk σ A (i,1)) :
    componentCount σ (insert i A) = componentCount σ A := by
  classical
  have hc (q : Components σ A) : collapse σ A i q = q := by
    unfold collapse
    split_ifs with hq
    · exact h.symm.trans hq.symm
    · rfl
  have hinj : Function.Injective (componentMap σ (Finset.subset_insert i A)) := by
    intro x y hxy
    have hh := congrArg (collapsedComponent σ A i) hxy
    simpa only [collapsedComponent_map, hc] using hh
  exact (Fintype.card_of_bijective ⟨hinj,componentMap_surjective σ _⟩).symm

abbrev VertexCycles (σ : Equiv.Perm (Dart m)) :=
  Quotient (Equiv.Perm.SameCycle.setoid σ)
instance (σ : Equiv.Perm (Dart m)) : Fintype (VertexCycles σ) := Fintype.ofFinite _

def vertexCycleCount (σ : Equiv.Perm (Dart m)) : ℕ := Fintype.card (VertexCycles σ)

theorem sameCycle_component (σ : Equiv.Perm (Dart m)) (A : Finset (Fin m))
    (x y : Dart m) (h : σ.SameCycle x y) : componentMk σ A x = componentMk σ A y := by
  obtain ⟨n,rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact ih.trans (component_rotation σ A _)

/-- With no selected edges, the connectivity quotient is exactly the vertex-cycle quotient. -/
def emptyComponentsEquiv (σ : Equiv.Perm (Dart m)) : Components σ ∅ ≃ VertexCycles σ where
  toFun := Quot.lift (fun d => Quotient.mk _ d) (by
    intro x y hxy
    rcases hxy with rfl | ⟨i,hi,_⟩
    · exact Quotient.sound (Equiv.Perm.sameCycle_apply_right.mpr (Equiv.Perm.SameCycle.refl _ _))
    · simp at hi)
  invFun := Quotient.lift (componentMk σ ∅) (sameCycle_component σ ∅)
  left_inv q := by induction q using Quot.ind with | mk x => rfl
  right_inv q := by induction q using Quotient.ind with | _ x => rfl

theorem componentCount_empty (σ : Equiv.Perm (Dart m)) :
    componentCount σ ∅ = vertexCycleCount σ := Fintype.card_congr (emptyComponentsEquiv σ)

#print axioms emptyComponentsEquiv
#print axioms componentCount_le_insert_add_one
#print axioms componentCount_insert_of_same
end Color.RibbonEuler
