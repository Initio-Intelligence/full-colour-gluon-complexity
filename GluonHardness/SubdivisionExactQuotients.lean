import GluonHardness.SubdivisionEuler

/-! Exact quotient equivalences for subdivision, without a genus-zero premise. -/
noncomputable section
namespace VariableSubdivision
open Color.MedialNetwork Color.RibbonEuler CombinatorialMap.EdgeInsertion CoalitionRibbonSplice

abbrev RawFaces {e : Nat} (σ : Equiv.Perm (Dart e)) (n : Fin e → Nat) :=
  Quotient (Equiv.Perm.SameCycle.setoid (rawBoundary σ n))
def faceMk {e : Nat} (σ : Equiv.Perm (Dart e)) (n : Fin e → Nat) (d : RawDart n) : RawFaces σ n := Quotient.mk _ d

theorem faceMk_step {e : Nat} (σ : Equiv.Perm (Dart e)) (n : Fin e → Nat) (d : RawDart n) :
    faceMk σ n (rawBoundary σ n d)=faceMk σ n d :=
  Quotient.sound (Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl _ _))

theorem zero_face {e : Nat} (σ : Equiv.Perm (Dart e)) (n : Fin e → Nat)
    (i : Fin e) (j : Fin (n i+1)) :
    faceMk σ n (segment n i j 0)=faceMk σ n (oldDart n (i,0)) := by
  refine Fin.induction rfl (fun j ih => ?_) j
  have h := faceMk_step σ n (segment n i j.castSucc 0)
  rw [boundary_zero_internal] at h
  exact h.trans ih

theorem one_face {e : Nat} (σ : Equiv.Perm (Dart e)) (n : Fin e → Nat)
    (i : Fin e) (j : Fin (n i+1)) :
    faceMk σ n (segment n i j 1)=faceMk σ n (oldDart n (i,1)) := by
  refine Fin.reverseInduction rfl (fun j ih => ?_) j
  have h := faceMk_step σ n (segment n i j.succ 1)
  rw [boundary_one_internal] at h
  exact h.trans ih

theorem faceMk_projection {e : Nat} (σ : Equiv.Perm (Dart e)) (n : Fin e → Nat) (d : RawDart n) :
    faceMk σ n d=faceMk σ n (oldDart n (sourceProjection n d)) := by
  rcases d with ⟨⟨i,j⟩,s⟩
  fin_cases s
  · exact zero_face σ n i j
  · exact one_face σ n i j

theorem faceMk_old_step {e : Nat} (σ : Equiv.Perm (Dart e)) (n : Fin e → Nat) (d : Dart e) :
    faceMk σ n (oldDart n (oldBoundary σ d))=faceMk σ n (oldDart n d) := by
  rcases d with ⟨i,s⟩
  fin_cases s
  · have h := faceMk_step σ n (segment n i (Fin.last (n i)) 0)
    rw [boundary_zero_last] at h
    exact h.trans (zero_face σ n i (Fin.last (n i)))
  · have h := faceMk_step σ n (segment n i 0 1)
    rw [boundary_one_zero] at h
    exact h.trans (one_face σ n i 0)

def faceInverse {e : Nat} (σ : Equiv.Perm (Dart e)) (n : Fin e → Nat) : OldFace σ → RawFaces σ n :=
  invariantMap (oldBoundary σ) (fun d => faceMk σ n (oldDart n d)) (faceMk_old_step σ n)

def faceEquiv {e : Nat} (σ : Equiv.Perm (Dart e)) (n : Fin e → Nat) : RawFaces σ n ≃ OldFace σ where
  toFun := faceMap σ n
  invFun := faceInverse σ n
  left_inv q := by
    induction q using Quotient.ind with
    | _ d => exact (faceMk_projection σ n d).symm
  right_inv q := by
    induction q using Quotient.ind with
    | _ d =>
      change Quotient.mk _ (sourceProjection n (oldDart n d))=Quotient.mk _ d
      rw [projection_old]

theorem face_count_unconditional {e : Nat} (σ : Equiv.Perm (Dart e)) (n : Fin e → Nat) :
    orbitCount (rawBoundary σ n)=orbitCount (oldBoundary σ) := Fintype.card_congr (faceEquiv σ n)

@[simp] theorem projection_new {e : Nat} (n : Fin e → Nat) (d : InternalDart n) :
    sourceProjection n (newDart n d)=(d.1.1,d.2) := by
  rcases d with ⟨⟨i,j⟩,s⟩; fin_cases s <;> rfl

def componentInverse {e : Nat} (σ : Equiv.Perm (Dart e)) (n : Fin e → Nat) :
    RawComponents σ n → PairComponents σ (edgeSwitch (fun _ => true)) :=
  Quot.lift (fun d => pairMk σ (edgeSwitch (fun _ => true)) (sourceProjection n d)) (by
    intro x y h
    rcases h with rfl | rfl
    · obtain ⟨x,rfl⟩ := (dartDecomposition n).symm.surjective x
      rcases x with d | d
      · change pairMk _ _ (sourceProjection n (oldDart n d))=
          pairMk _ _ (sourceProjection n (rawRotation σ n (oldDart n d)))
        rw [rotation_old,projection_old,projection_old]
        exact pair_rotation _ _ _
      · change pairMk _ _ (sourceProjection n (newDart n d))=
          pairMk _ _ (sourceProjection n (rawRotation σ n (newDart n d)))
        rw [rotation_new,projection_new,projection_new]
        exact pair_edge _ _ _
    · exact pair_edge σ (edgeSwitch (fun _ => true)) (sourceProjection n x))

theorem componentMap_injective {e : Nat} (σ : Equiv.Perm (Dart e)) (n : Fin e → Nat) :
    Function.Injective (componentMap σ n) := by
  have hi : Function.LeftInverse (componentInverse σ n) (componentMap σ n) := by
    intro q
    induction q using Quot.ind with
    | mk d =>
      change pairMk _ _ (sourceProjection n (oldDart n d))=pairMk _ _ d
      rw [projection_old]
  exact hi.injective

def componentEquiv {e : Nat} (σ : Equiv.Perm (Dart e)) (n : Fin e → Nat) :
    PairComponents σ (edgeSwitch (fun _ => true)) ≃ RawComponents σ n :=
  Equiv.ofBijective (componentMap σ n) ⟨componentMap_injective σ n,componentMap_surjective σ n⟩

theorem component_count_unconditional {e : Nat} (σ : Equiv.Perm (Dart e)) (n : Fin e → Nat) :
    Fintype.card (RawComponents σ n)=Color.RibbonEuler.componentCount σ Finset.univ :=
  Fintype.card_congr ((componentEquiv σ n).symm.trans (standardComponents σ))

abbrev RawVertices {e : Nat} (σ : Equiv.Perm (Dart e)) (n : Fin e → Nat) :=
  Quotient (Equiv.Perm.SameCycle.setoid (rawRotation σ n))
def vertexMk {e : Nat} (σ : Equiv.Perm (Dart e)) (n : Fin e → Nat) (d : RawDart n) : RawVertices σ n := Quotient.mk _ d

theorem vertexMk_step {e : Nat} (σ : Equiv.Perm (Dart e)) (n : Fin e → Nat) (d : RawDart n) :
    vertexMk σ n (rawRotation σ n d)=vertexMk σ n d :=
  Quotient.sound (Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl _ _))

def vertexOldLift {e : Nat} (σ : Equiv.Perm (Dart e)) (n : Fin e → Nat) : OldVertex σ → RawVertices σ n :=
  invariantMap σ (fun d => vertexMk σ n (oldDart n d)) (by
    intro d
    rw [← rotation_old]
    exact vertexMk_step σ n _)

def vertexInverse {e : Nat} (σ : Equiv.Perm (Dart e)) (n : Fin e → Nat) :
    OldVertex σ ⊕ (Σ i : Fin e,Fin (n i)) → RawVertices σ n :=
  Sum.elim (vertexOldLift σ n) (fun j => vertexMk σ n (newDart n (j,0)))

def vertexEquiv {e : Nat} (σ : Equiv.Perm (Dart e)) (n : Fin e → Nat) :
    RawVertices σ n ≃ OldVertex σ ⊕ (Σ i : Fin e,Fin (n i)) where
  toFun := vertexMap σ n
  invFun := vertexInverse σ n
  left_inv q := by
    induction q using Quotient.ind with
    | _ d =>
      obtain ⟨d,rfl⟩ := (dartDecomposition n).symm.surjective d
      rcases d with d | ⟨j,s⟩
      · change vertexInverse σ n (vertexLabel σ n (oldDart n d))=vertexMk σ n (oldDart n d)
        rw [vertexLabel_old]
        rfl
      · change vertexInverse σ n (vertexLabel σ n (newDart n (j,s)))=vertexMk σ n (newDart n (j,s))
        rw [vertexLabel_new]
        fin_cases s
        · rfl
        · have h := vertexMk_step σ n (newDart n (j,0))
          rw [rotation_new] at h
          exact h.symm
  right_inv q := by
    rcases q with q | j
    · induction q using Quotient.ind with
      | _ d => exact vertexLabel_old σ n d
    · exact vertexLabel_new σ n (j,0)

theorem vertex_count_unconditional {e : Nat} (σ : Equiv.Perm (Dart e)) (n : Fin e → Nat) :
    orbitCount (rawRotation σ n)=orbitCount σ+∑ i : Fin e,n i := by
  have h := Fintype.card_congr (vertexEquiv σ n)
  simpa only [Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin,RawVertices,OldVertex,orbitCount] using h

/-- Subdivision preserves the complete Euler defect for every source rotation,
so degree-two paths may be suppressed as well as inserted. -/
theorem defect_preserved {e : Nat} (σ : Equiv.Perm (Dart e)) (n : Fin e → Nat) :
    defect (standardRotation σ n) Finset.univ=defect σ Finset.univ := by
  unfold defect
  rw [standard_component_count,standard_vertex_count,standard_face_count,
    component_count_unconditional,vertex_count_unconditional,face_count_unconditional,old_face_count]
  simp only [Finset.card_univ,Fintype.card_fin,edge_count_add,Nat.cast_add]
  change _=2*(Color.RibbonEuler.componentCount σ Finset.univ : Int)+e-(orbitCount σ : Int)-orbitCount (oldBoundary σ)
  ring

theorem genus_zero_iff {e : Nat} (σ : Equiv.Perm (Dart e)) (n : Fin e → Nat) :
    ((vertexCycleCount (standardRotation σ n) : Int)-Fintype.card (Edges n)+
      boundaryCycleCount (standardRotation σ n) (selected Finset.univ)=
        2*Color.RibbonEuler.componentCount (standardRotation σ n) Finset.univ) ↔
    ((vertexCycleCount σ : Int)-e+boundaryCycleCount σ (selected Finset.univ)=
      2*Color.RibbonEuler.componentCount σ Finset.univ) := by
  have h := defect_preserved σ n
  unfold defect at h
  simp only [Finset.card_univ,Fintype.card_fin] at h
  omega

#print axioms faceEquiv
#print axioms componentEquiv
#print axioms vertexEquiv
#print axioms defect_preserved
#print axioms genus_zero_iff
end VariableSubdivision
