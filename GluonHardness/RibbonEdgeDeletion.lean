import GluonHardness.PermutationFirstReturnEuler

/-! Actual edge deletion by first-return restriction of the vertex rotation. -/
noncomputable section
namespace RibbonEdgeDeletion
open Color.MedialNetwork Color.RibbonEuler CoalitionRibbonSplice CombinatorialMap.EdgeInsertion
variable {m : Nat}

def selectedDarts (A : Finset (Fin m)) : Finset (Dart m) := A.product Finset.univ

@[simp] theorem mem_selectedDarts (A : Finset (Fin m)) (d : Dart m) :
    d∈selectedDarts A ↔ d.1∈A := by simp [selectedDarts]

def retainedFlip (A : Finset (Fin m)) : Equiv.Perm (selectedDarts A) :=
  (edgeSwitch (selected A)).subtypePerm (by
    intro d
    simp only [mem_selectedDarts]
    rfl)

theorem retainedFlip_val (A : Finset (Fin m)) (d : selectedDarts A) :
    (retainedFlip A d).val=edgeSwitch (selected A) d.val := rfl

theorem omitted_fixed (A : Finset (Fin m)) (d : Dart m) (hd : d∉selectedDarts A) :
    edgeSwitch (selected A) d=d := by
  have he : d.1∉A := by simpa only [mem_selectedDarts] using hd
  simp [edgeSwitch,selected,he]

def partialComponents (σ : Equiv.Perm (Dart m)) (A : Finset (Fin m)) :
    PairComponents σ (edgeSwitch (selected A)) ≃ Color.RibbonEuler.Components σ A where
  toFun := Quot.lift (Color.RibbonEuler.componentMk σ A) (by
    intro x y h
    rcases h with rfl | rfl
    · exact component_rotation _ _ _
    · exact component_edgeSwitch σ A x)
  invFun := Quot.lift (pairMk σ (edgeSwitch (selected A))) (by
    intro x y h
    rcases h with rfl | ⟨i,hi,rfl,rfl⟩
    · exact pair_rotation _ _ _
    · simpa [edgeSwitch,selected,hi] using pair_edge σ (edgeSwitch (selected A)) (i,0))
  left_inv q := by induction q using Quot.ind with | mk d => rfl
  right_inv q := by induction q using Quot.ind with | mk d => rfl

def edgeIndex (A : Finset (Fin m)) : A ≃ Fin A.card :=
  (Fintype.equivFin A).trans (finCongr (Fintype.card_coe A))

def splitDart (A : Finset (Fin m)) : selectedDarts A ≃ A × Fin 2 where
  toFun d := (⟨d.val.1,(mem_selectedDarts A d.val).mp d.property⟩,d.val.2)
  invFun d := ⟨(d.1.val,d.2),(mem_selectedDarts A _).mpr d.1.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def enumeration (A : Finset (Fin m)) : selectedDarts A ≃ Dart A.card :=
  (splitDart A).trans (Equiv.prodCongr (edgeIndex A) (Equiv.refl _))

def rawRotation (σ : Equiv.Perm (Dart m)) (A : Finset (Fin m)) : Equiv.Perm (selectedDarts A) :=
  PermutationFirstReturn.restrict σ (selectedDarts A)

def rotation (σ : Equiv.Perm (Dart m)) (A : Finset (Fin m)) : Equiv.Perm (Dart A.card) :=
  (enumeration A).symm.trans ((rawRotation σ A).trans (enumeration A))

theorem enumeration_rotation (σ : Equiv.Perm (Dart m)) (A : Finset (Fin m)) (d : selectedDarts A) :
    enumeration A (rawRotation σ A d)=rotation σ A (enumeration A d) := by simp [rotation]

theorem enumeration_flip (A : Finset (Fin m)) (d : selectedDarts A) :
    enumeration A (retainedFlip A d)=edgeSwitch (fun _ => true) (enumeration A d) := by
  have hd := (mem_selectedDarts A d.val).mp d.property
  rcases d with ⟨⟨i,s⟩,hd'⟩
  apply Prod.ext
  · rfl
  · change (if selected A i then (Equiv.swap 0 1) s else s)=(Equiv.swap 0 1) s
    simp [selected,hd]

theorem enumeration_boundary (σ : Equiv.Perm (Dart m)) (A : Finset (Fin m)) (d : selectedDarts A) :
    enumeration A ((retainedFlip A).trans (rawRotation σ A).symm d)=
      boundaryPermutation (rotation σ A) (selected Finset.univ) (enumeration A d) := by
  change enumeration A ((rawRotation σ A).symm (retainedFlip A d))=
    enumeration A ((rawRotation σ A).symm ((enumeration A).symm
      (edgeSwitch (selected Finset.univ) (enumeration A d))))
  rw [edgeSwitch_full,← enumeration_flip,Equiv.symm_apply_apply]

theorem raw_euler (σ : Equiv.Perm (Dart m)) (A : Finset (Fin m))
    (hfull : (vertexCycleCount σ : Int)-m+boundaryCycleCount σ (selected Finset.univ)=
      2*Color.RibbonEuler.componentCount σ Finset.univ) :
    (orbitCount (rawRotation σ A) : Int)-A.card+
      orbitCount ((retainedFlip A).trans (rawRotation σ A).symm)=
        2*Fintype.card (PairComponents (rawRotation σ A) (retainedFlip A)) := by
  apply PermutationFirstReturn.euler_restriction σ (edgeSwitch (selected A)) (selectedDarts A)
    (retainedFlip A) A.card (retainedFlip_val A) (omitted_fixed A)
  have hs := subset_euler σ hfull A
  have hc := Fintype.card_congr (partialComponents σ A)
  change Fintype.card (PairComponents σ (edgeSwitch (selected A)))=Color.RibbonEuler.componentCount σ A at hc
  change (orbitCount ((edgeSwitch (selected A)).trans σ.symm) : Int)=
    2*Color.RibbonEuler.componentCount σ A+A.card-orbitCount σ at hs
  rw [hc]
  omega

theorem vertex_count (σ : Equiv.Perm (Dart m)) (A : Finset (Fin m)) :
    vertexCycleCount (rotation σ A)=orbitCount (rawRotation σ A) :=
  (Fintype.card_congr (cycleTransport (enumeration A) (rawRotation σ A)
    (rotation σ A) (enumeration_rotation σ A))).symm

theorem face_count (σ : Equiv.Perm (Dart m)) (A : Finset (Fin m)) :
    boundaryCycleCount (rotation σ A) (selected Finset.univ)=
      orbitCount ((retainedFlip A).trans (rawRotation σ A).symm) :=
  (Fintype.card_congr (cycleTransport (enumeration A) ((retainedFlip A).trans (rawRotation σ A).symm)
    (boundaryPermutation (rotation σ A) (selected Finset.univ)) (enumeration_boundary σ A))).symm

theorem component_count (σ : Equiv.Perm (Dart m)) (A : Finset (Fin m)) :
    Color.RibbonEuler.componentCount (rotation σ A) Finset.univ=
      Fintype.card (PairComponents (rawRotation σ A) (retainedFlip A)) :=
  (Fintype.card_congr ((pairTransport (enumeration A) (rawRotation σ A) (retainedFlip A)
    (rotation σ A) (edgeSwitch (fun _ => true)) (enumeration_rotation σ A)
    (enumeration_flip A)).trans (standardComponents (rotation σ A)))).symm

/-- Deleting any selected complement of edges from a genus-zero rotation and
then dropping its unused vertices preserves the actual genus-zero equation. -/
theorem genus_zero (σ : Equiv.Perm (Dart m)) (A : Finset (Fin m))
    (hfull : (vertexCycleCount σ : Int)-m+boundaryCycleCount σ (selected Finset.univ)=
      2*Color.RibbonEuler.componentCount σ Finset.univ) :
    (vertexCycleCount (rotation σ A) : Int)-A.card+boundaryCycleCount (rotation σ A) (selected Finset.univ)=
      2*Color.RibbonEuler.componentCount (rotation σ A) Finset.univ := by
  rw [vertex_count,face_count,component_count]
  exact raw_euler σ A hfull

#print axioms genus_zero
end RibbonEdgeDeletion
