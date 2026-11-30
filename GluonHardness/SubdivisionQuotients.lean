import GluonHardness.SubdivisionRotation

/-! Actual quotient bounds for variable-length subdivisions. -/
noncomputable section
namespace VariableSubdivision
open Color.MedialNetwork Color.RibbonEuler CombinatorialMap.EdgeInsertion CoalitionRibbonSplice

def invariantMap {D A : Type*} [Finite D] (σ : Equiv.Perm D) (f : D → A)
    (hf : ∀ d,f (σ d)=f d) : Quotient (Equiv.Perm.SameCycle.setoid σ) → A :=
  Quotient.lift f (by
    intro x y h
    obtain ⟨k,rfl⟩ := h.exists_nat_pow_eq
    suffices hh : ∀ k d,f ((σ^k) d)=f d by exact (hh k x).symm
    intro k
    induction k with
    | zero => intro d; rfl
    | succ k ih => intro d; rw [pow_succ',Equiv.Perm.mul_apply,hf,ih])

def oldBoundary {e : Nat} (σ : Equiv.Perm (Dart e)) : Equiv.Perm (Dart e) :=
  (edgeSwitch (fun _ => true)).trans σ.symm
abbrev OldFace {e : Nat} (σ : Equiv.Perm (Dart e)) := Quotient (Equiv.Perm.SameCycle.setoid (oldBoundary σ))
instance {e : Nat} (σ : Equiv.Perm (Dart e)) : Fintype (OldFace σ) := Fintype.ofFinite _

def sourceProjection {e : Nat} (extra : Fin e → Nat) (d : RawDart extra) : Dart e := (d.1.1,d.2)
@[simp] theorem projection_old {e : Nat} (extra : Fin e → Nat) (d : Dart e) :
    sourceProjection extra (oldDart extra d)=d := by
  rcases d with ⟨i,s⟩; fin_cases s <;> rfl

def faceLabel {e : Nat} (σ : Equiv.Perm (Dart e)) (extra : Fin e → Nat) (d : RawDart extra) : OldFace σ :=
  Quotient.mk _ (sourceProjection extra d)

theorem faceLabel_step {e : Nat} (σ : Equiv.Perm (Dart e)) (extra : Fin e → Nat) (d : RawDart extra) :
    faceLabel σ extra (rawBoundary σ extra d)=faceLabel σ extra d := by
  rcases d with ⟨⟨i,j⟩,s⟩
  fin_cases s
  · change faceLabel σ extra (rawBoundary σ extra (segment extra i j 0))=_
    refine Fin.lastCases ?_ (fun j => ?_) j
    · rw [boundary_zero_last]
      simp only [faceLabel,projection_old]
      change Quotient.mk _ (oldBoundary σ (i,0))=Quotient.mk _ (i,0)
      exact Quotient.sound (Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl _ _))
    · rw [boundary_zero_internal]; rfl
  · change faceLabel σ extra (rawBoundary σ extra (segment extra i j 1))=_
    refine Fin.cases ?_ (fun j => ?_) j
    · rw [boundary_one_zero]
      simp only [faceLabel,projection_old]
      change Quotient.mk _ (oldBoundary σ (i,1))=Quotient.mk _ (i,1)
      exact Quotient.sound (Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl _ _))
    · rw [boundary_one_internal]; rfl

def faceMap {e : Nat} (σ : Equiv.Perm (Dart e)) (extra : Fin e → Nat) :
    Quotient (Equiv.Perm.SameCycle.setoid (rawBoundary σ extra)) → OldFace σ :=
  invariantMap _ _ (faceLabel_step σ extra)

theorem faceMap_surjective {e : Nat} (σ : Equiv.Perm (Dart e)) (extra : Fin e → Nat) :
    Function.Surjective (faceMap σ extra) := by
  intro q
  induction q using Quotient.ind with
  | _ d =>
    refine ⟨Quotient.mk _ (oldDart extra d),?_⟩
    change Quotient.mk _ (sourceProjection extra (oldDart extra d))=Quotient.mk _ d
    rw [projection_old]

theorem face_count_lower {e : Nat} (σ : Equiv.Perm (Dart e)) (extra : Fin e → Nat) :
    orbitCount (oldBoundary σ)≤orbitCount (rawBoundary σ extra) :=
  Fintype.card_le_of_surjective _ (faceMap_surjective σ extra)

def vertexLabel {e : Nat} (σ : Equiv.Perm (Dart e)) (extra : Fin e → Nat) (d : RawDart extra) :
    OldVertex σ ⊕ (Σ i : Fin e,Fin (extra i)) :=
  match dartDecomposition extra d with
  | .inl d => .inl (Quotient.mk _ d)
  | .inr (j,_) => .inr j

@[simp] theorem vertexLabel_old {e : Nat} (σ : Equiv.Perm (Dart e)) (extra : Fin e → Nat) (d : Dart e) :
    vertexLabel σ extra (oldDart extra d)=.inl (Quotient.mk _ d) := by simp [vertexLabel,oldDart]
@[simp] theorem vertexLabel_new {e : Nat} (σ : Equiv.Perm (Dart e)) (extra : Fin e → Nat) (d : InternalDart extra) :
    vertexLabel σ extra (newDart extra d)=.inr d.1 := by simp [vertexLabel,newDart]

theorem vertexLabel_step {e : Nat} (σ : Equiv.Perm (Dart e)) (extra : Fin e → Nat) (d : RawDart extra) :
    vertexLabel σ extra (rawRotation σ extra d)=vertexLabel σ extra d := by
  obtain ⟨d,rfl⟩ := (dartDecomposition extra).symm.surjective d
  rcases d with d | d
  · change vertexLabel σ extra (rawRotation σ extra (oldDart extra d))=vertexLabel σ extra (oldDart extra d)
    rw [rotation_old,vertexLabel_old,vertexLabel_old]
    exact congrArg Sum.inl (Quotient.sound (Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl _ _)))
  · change vertexLabel σ extra (rawRotation σ extra (newDart extra d))=vertexLabel σ extra (newDart extra d)
    rw [rotation_new,vertexLabel_new,vertexLabel_new]
    rfl

def vertexMap {e : Nat} (σ : Equiv.Perm (Dart e)) (extra : Fin e → Nat) :
    Quotient (Equiv.Perm.SameCycle.setoid (rawRotation σ extra)) →
      OldVertex σ ⊕ (Σ i : Fin e,Fin (extra i)) := invariantMap _ _ (vertexLabel_step σ extra)

theorem vertexMap_surjective {e : Nat} (σ : Equiv.Perm (Dart e)) (extra : Fin e → Nat) :
    Function.Surjective (vertexMap σ extra) := by
  intro q
  rcases q with q | j
  · induction q using Quotient.ind with
    | _ d => exact ⟨Quotient.mk _ (oldDart extra d),vertexLabel_old σ extra d⟩
  · exact ⟨Quotient.mk _ (newDart extra (j,0)),vertexLabel_new σ extra (j,0)⟩

theorem vertex_count_lower {e : Nat} (σ : Equiv.Perm (Dart e)) (extra : Fin e → Nat) :
    orbitCount σ+(∑ i : Fin e,extra i)≤orbitCount (rawRotation σ extra) := by
  have h := Fintype.card_le_of_surjective _ (vertexMap_surjective σ extra)
  simpa only [Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin,OldVertex,orbitCount] using h

abbrev RawComponents {e : Nat} (σ : Equiv.Perm (Dart e)) (extra : Fin e → Nat) :=
  PairComponents (rawRotation σ extra) (rawFlip extra)
def componentMk {e : Nat} (σ : Equiv.Perm (Dart e)) (extra : Fin e → Nat) (d : RawDart extra) : RawComponents σ extra :=
  pairMk _ _ d

theorem segment_component {e : Nat} (σ : Equiv.Perm (Dart e)) (extra : Fin e → Nat)
    (i : Fin e) (j : Fin (extra i+1)) :
    componentMk σ extra (segment extra i j 0)=componentMk σ extra (segment extra i 0 0) := by
  refine Fin.induction rfl (fun j ih => ?_) j
  have he := pair_edge (rawRotation σ extra) (rawFlip extra) (segment extra i j.castSucc 0)
  change componentMk σ extra (segment extra i j.castSucc 0)=
    componentMk σ extra (newDart extra (⟨i,j⟩,1)) at he
  have hr := pair_rotation (rawRotation σ extra) (rawFlip extra) (newDart extra (⟨i,j⟩,1))
  change componentMk σ extra (newDart extra (⟨i,j⟩,1))=
    componentMk σ extra (rawRotation σ extra (newDart extra (⟨i,j⟩,1))) at hr
  rw [rotation_new] at hr
  exact (he.trans hr).symm.trans ih

theorem raw_component {e : Nat} (σ : Equiv.Perm (Dart e)) (extra : Fin e → Nat) (d : RawDart extra) :
    componentMk σ extra d=componentMk σ extra (oldDart extra (d.1.1,0)) := by
  rcases d with ⟨⟨i,j⟩,s⟩
  fin_cases s
  · exact segment_component σ extra i j
  · have h := pair_edge (rawRotation σ extra) (rawFlip extra) (segment extra i j 0)
    exact h.symm.trans (segment_component σ extra i j)

def componentMap {e : Nat} (σ : Equiv.Perm (Dart e)) (extra : Fin e → Nat) :
    PairComponents σ (edgeSwitch (fun _ => true)) → RawComponents σ extra :=
  Quot.lift (fun d => componentMk σ extra (oldDart extra d)) (by
    intro x y h
    rcases h with rfl | rfl
    · rw [← rotation_old]
      exact pair_rotation _ _ _
    · exact (raw_component σ extra (oldDart extra x)).trans
        (raw_component σ extra (oldDart extra (edgeSwitch (fun _ => true) x))).symm)

theorem componentMap_surjective {e : Nat} (σ : Equiv.Perm (Dart e)) (extra : Fin e → Nat) :
    Function.Surjective (componentMap σ extra) := by
  intro q
  induction q using Quot.ind with
  | mk d => exact ⟨pairMk _ _ (d.1.1,0),(raw_component σ extra d).symm⟩

theorem component_count_upper {e : Nat} (σ : Equiv.Perm (Dart e)) (extra : Fin e → Nat) :
    Fintype.card (RawComponents σ extra)≤Color.RibbonEuler.componentCount σ Finset.univ := by
  have h := Fintype.card_le_of_surjective _ (componentMap_surjective σ extra)
  exact h.trans_eq (Fintype.card_congr (standardComponents σ))

#print axioms face_count_lower
#print axioms vertex_count_lower
#print axioms component_count_upper
end VariableSubdivision
