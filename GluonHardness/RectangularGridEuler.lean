import GluonHardness.RectangularGridComponents

noncomputable section
namespace RectangularGrid
open CoalitionRibbonSplice CombinatorialMap.EdgeInsertion Color.RibbonEuler Color.MedialNetwork

/-- Every lattice point is incident to a horizontal edge when width is positive. -/
theorem vertex_surjective (w h : Nat) :
    Function.Surjective (@vertex (w+1) (h+1)) := by
  rintro ⟨x,y⟩
  refine Fin.lastCases ?_ (fun x => ?_) x
  · refine ⟨(.inl (Fin.last w,y),1),?_⟩
    simp [vertex]
  · exact ⟨(.inl (x,y),0),rfl⟩

def vertexMap (w h : Nat) :
    Quotient (Equiv.Perm.SameCycle.setoid (rotation (w+1) (h+1))) → Vertex (w+1) (h+1) :=
  VariableSubdivision.invariantMap (rotation (w+1) (h+1)) vertex (vertex_rotation w h)

theorem vertexMap_surjective (w h : Nat) : Function.Surjective (vertexMap w h) := by
  intro v
  obtain ⟨d,hd⟩ := vertex_surjective w h v
  exact ⟨Quotient.mk _ d,hd⟩

theorem vertex_count_lower (w h : Nat) :
    (w+2)*(h+2)≤orbitCount (rotation (w+1) (h+1)) := by
  simpa only [Fintype.card_prod,Fintype.card_fin,orbitCount,Nat.add_assoc] using
    Fintype.card_le_of_surjective _ (vertexMap_surjective w h)

def enumeration (w h : Nat) : Dart w h ≃ Color.MedialNetwork.Dart (Fintype.card (Edge w h)) :=
  Equiv.prodCongr (Fintype.equivFin _) (Equiv.refl _)
def standardRotation (w h : Nat) : Equiv.Perm (Color.MedialNetwork.Dart (Fintype.card (Edge w h))) :=
  (enumeration w h).symm.trans ((rotation w h).trans (enumeration w h))

theorem enumeration_rotation (w h : Nat) (d : Dart w h) :
    enumeration w h (rotation w h d)=standardRotation w h (enumeration w h d) := by simp [standardRotation]
theorem enumeration_flip (w h : Nat) (d : Dart w h) :
    enumeration w h (flip w h d)=edgeSwitch (fun _ => true) (enumeration w h d) := rfl

theorem boundary_actual (w h : Nat) (d : Dart w h) :
    (rotation w h).symm (flip w h d)=boundary w h d := by simp [rotation]

theorem enumeration_boundary (w h : Nat) (d : Dart w h) :
    enumeration w h (boundary w h d)=
      boundaryPermutation (standardRotation w h) (selected Finset.univ) (enumeration w h d) := by
  change enumeration w h (boundary w h d)=
    enumeration w h ((rotation w h).symm ((enumeration w h).symm
      (edgeSwitch (selected Finset.univ) (enumeration w h d))))
  rw [edgeSwitch_full,← enumeration_flip,Equiv.symm_apply_apply,boundary_actual]

theorem standard_vertex_count (w h : Nat) :
    vertexCycleCount (standardRotation w h)=orbitCount (rotation w h) :=
  (Fintype.card_congr (cycleTransport (enumeration w h) (rotation w h)
    (standardRotation w h) (enumeration_rotation w h))).symm

theorem standard_face_count (w h : Nat) (hwh : 0<w+h) :
    boundaryCycleCount (standardRotation w h) (selected Finset.univ)=w*h+1 := by
  have he := (Fintype.card_congr (cycleTransport (enumeration w h) (boundary w h)
    (boundaryPermutation (standardRotation w h) (selected Finset.univ)) (enumeration_boundary w h))).symm
  exact he.trans (face_count w h hwh)

theorem standard_component_count (w h : Nat) :
    Color.RibbonEuler.componentCount (standardRotation (w+1) (h+1)) Finset.univ=1 := by
  have he := (Fintype.card_congr ((pairTransport (enumeration (w+1) (h+1))
    (rotation (w+1) (h+1)) (flip (w+1) (h+1)) (standardRotation (w+1) (h+1))
    (edgeSwitch (fun _ => true)) (enumeration_rotation _ _) (enumeration_flip _ _)).trans
      (standardComponents (standardRotation (w+1) (h+1))))).symm
  exact he.trans (component_count w h)

theorem edge_count (w h : Nat) : Fintype.card (Edge w h)=w*(h+1)+(w+1)*h := by
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]

theorem vertex_count (w h : Nat) : orbitCount (rotation (w+1) (h+1))=(w+2)*(h+2) := by
  have hlo := defect_nonneg (standardRotation (w+1) (h+1)) Finset.univ
  have hv := vertex_count_lower w h
  unfold defect at hlo
  rw [standard_component_count,standard_vertex_count,standard_face_count _ _ (by omega)] at hlo
  simp only [Finset.card_univ,Fintype.card_fin,edge_count] at hlo
  norm_num only [Nat.add_assoc] at hlo
  have ha : (w+2)*(h+2)+((w+1)*(h+1)+1)=((w+1)*(h+2)+(w+2)*(h+1))+2 := by ring
  omega

/-- The literal rectangular grid with its oriented cell and outer boundary
walks satisfies the genus-zero Euler equation, for all positive dimensions. -/
theorem genus_zero (w h : Nat) :
    (vertexCycleCount (standardRotation (w+1) (h+1)) : Int)-Fintype.card (Edge (w+1) (h+1))+
      boundaryCycleCount (standardRotation (w+1) (h+1)) (selected Finset.univ)=
        2*Color.RibbonEuler.componentCount (standardRotation (w+1) (h+1)) Finset.univ := by
  rw [standard_vertex_count,vertex_count,standard_face_count _ _ (by omega),standard_component_count,edge_count]
  push_cast
  ring

theorem vertex_sameCycle_iff (w h : Nat) (d f : Dart (w+1) (h+1)) :
    (rotation (w+1) (h+1)).SameCycle d f ↔ vertex d=vertex f := by
  have hcard : Fintype.card (Quotient (Equiv.Perm.SameCycle.setoid (rotation (w+1) (h+1))))=
      Fintype.card (Vertex (w+1) (h+1)) := by
    simpa only [Fintype.card_prod,Fintype.card_fin,orbitCount,Nat.add_assoc] using vertex_count w h
  have hinj : Function.Injective (vertexMap w h) :=
    (Fintype.bijective_iff_surjective_and_card _).mpr ⟨vertexMap_surjective w h,hcard⟩ |>.1
  constructor
  · intro hs; exact congrArg (vertexMap w h) (Quotient.sound hs)
  · intro he; exact Quotient.exact (hinj he)

#print axioms genus_zero
#print axioms vertex_sameCycle_iff
end RectangularGrid
