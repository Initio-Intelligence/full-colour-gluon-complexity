import GluonHardness.SubdivisionQuotients

/-! Genus-zero preservation under independently specified positive path lengths. -/
noncomputable section
namespace VariableSubdivision
open Color.MedialNetwork Color.RibbonEuler CombinatorialMap.EdgeInsertion CoalitionRibbonSplice

def rawEnumeration {e : Nat} (extra : Fin e → Nat) : RawDart extra ≃ Dart (Fintype.card (Edges extra)) :=
  Equiv.prodCongr (edgeEnumeration extra) (Equiv.refl _)
def standardRotation {e : Nat} (σ : Equiv.Perm (Dart e)) (extra : Fin e → Nat) :
    Equiv.Perm (Dart (Fintype.card (Edges extra))) :=
  ((rawEnumeration extra).symm.trans (rawRotation σ extra)).trans (rawEnumeration extra)

theorem enumeration_rotation {e : Nat} (σ : Equiv.Perm (Dart e)) (extra : Fin e → Nat) (d : RawDart extra) :
    rawEnumeration extra (rawRotation σ extra d)=standardRotation σ extra (rawEnumeration extra d) := by
  simp [standardRotation]
theorem enumeration_flip {e : Nat} (extra : Fin e → Nat) (d : RawDart extra) :
    rawEnumeration extra (rawFlip extra d)=edgeSwitch (fun _ => true) (rawEnumeration extra d) := rfl
theorem enumeration_boundary {e : Nat} (σ : Equiv.Perm (Dart e)) (extra : Fin e → Nat) (d : RawDart extra) :
    rawEnumeration extra (rawBoundary σ extra d)=
      boundaryPermutation (standardRotation σ extra) (selected Finset.univ) (rawEnumeration extra d) := by
  change rawEnumeration extra ((rawRotation σ extra).symm (rawFlip extra d))=
    rawEnumeration extra ((rawRotation σ extra).symm ((rawEnumeration extra).symm
      (edgeSwitch (selected Finset.univ) (rawEnumeration extra d))))
  rw [edgeSwitch_full,← enumeration_flip,Equiv.symm_apply_apply]

theorem standard_vertex_count {e : Nat} (σ : Equiv.Perm (Dart e)) (extra : Fin e → Nat) :
    vertexCycleCount (standardRotation σ extra)=orbitCount (rawRotation σ extra) :=
  (Fintype.card_congr (cycleTransport (rawEnumeration extra) (rawRotation σ extra)
    (standardRotation σ extra) (enumeration_rotation σ extra))).symm

theorem standard_face_count {e : Nat} (σ : Equiv.Perm (Dart e)) (extra : Fin e → Nat) :
    boundaryCycleCount (standardRotation σ extra) (selected Finset.univ)=orbitCount (rawBoundary σ extra) :=
  (Fintype.card_congr (cycleTransport (rawEnumeration extra) (rawBoundary σ extra)
    (boundaryPermutation (standardRotation σ extra) (selected Finset.univ)) (enumeration_boundary σ extra))).symm

theorem standard_component_count {e : Nat} (σ : Equiv.Perm (Dart e)) (extra : Fin e → Nat) :
    Color.RibbonEuler.componentCount (standardRotation σ extra) Finset.univ=Fintype.card (RawComponents σ extra) :=
  (Fintype.card_congr ((pairTransport (rawEnumeration extra) (rawRotation σ extra) (rawFlip extra)
    (standardRotation σ extra) (edgeSwitch (fun _ => true)) (enumeration_rotation σ extra)
    (enumeration_flip extra)).trans (standardComponents (standardRotation σ extra)))).symm

theorem old_face_count {e : Nat} (σ : Equiv.Perm (Dart e)) :
    boundaryCycleCount σ (selected Finset.univ)=orbitCount (oldBoundary σ) := by
  change orbitCount (boundaryPermutation σ (selected Finset.univ))=_
  unfold boundaryPermutation oldBoundary
  rw [edgeSwitch_full]

theorem edge_count_add {e : Nat} (extra : Fin e → Nat) :
    Fintype.card (Edges extra)=e+∑ i : Fin e,extra i := by
  rw [edge_count]
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
  omega

theorem genus_zero {e : Nat} (σ : Equiv.Perm (Dart e)) (extra : Fin e → Nat)
    (hsource : (vertexCycleCount σ : Int)-e+boundaryCycleCount σ (selected Finset.univ)=
      2*Color.RibbonEuler.componentCount σ Finset.univ) :
    (vertexCycleCount (standardRotation σ extra) : Int)-Fintype.card (Edges extra)+
      boundaryCycleCount (standardRotation σ extra) (selected Finset.univ)=
      2*Color.RibbonEuler.componentCount (standardRotation σ extra) Finset.univ := by
  have hlo := defect_nonneg (standardRotation σ extra) Finset.univ
  have hv := vertex_count_lower σ extra
  have hf := face_count_lower σ extra
  have hk := component_count_upper σ extra
  rw [old_face_count] at hsource
  change (orbitCount σ : Int)-e+orbitCount (oldBoundary σ)=_ at hsource
  unfold defect at hlo
  rw [standard_vertex_count,standard_face_count,standard_component_count] at hlo ⊢
  simp only [Finset.card_univ,Fintype.card_fin,edge_count_add] at hlo ⊢
  omega

theorem vertex_count_exact {e : Nat} (σ : Equiv.Perm (Dart e)) (extra : Fin e → Nat)
    (hsource : (vertexCycleCount σ : Int)-e+boundaryCycleCount σ (selected Finset.univ)=
      2*Color.RibbonEuler.componentCount σ Finset.univ) :
    orbitCount (rawRotation σ extra)=orbitCount σ+∑ i : Fin e,extra i := by
  have he := genus_zero σ extra hsource
  have hv := vertex_count_lower σ extra
  have hf := face_count_lower σ extra
  have hk := component_count_upper σ extra
  rw [old_face_count] at hsource
  change (orbitCount σ : Int)-e+orbitCount (oldBoundary σ)=_ at hsource
  rw [standard_vertex_count,standard_face_count,standard_component_count,edge_count_add] at he
  omega

theorem face_count_exact {e : Nat} (σ : Equiv.Perm (Dart e)) (extra : Fin e → Nat)
    (hsource : (vertexCycleCount σ : Int)-e+boundaryCycleCount σ (selected Finset.univ)=
      2*Color.RibbonEuler.componentCount σ Finset.univ) :
    orbitCount (rawBoundary σ extra)=orbitCount (oldBoundary σ) := by
  have he := genus_zero σ extra hsource
  have hv := vertex_count_exact σ extra hsource
  have hf := face_count_lower σ extra
  have hk := component_count_upper σ extra
  rw [old_face_count] at hsource
  change (orbitCount σ : Int)-e+orbitCount (oldBoundary σ)=_ at hsource
  rw [standard_vertex_count,standard_face_count,standard_component_count,edge_count_add,hv] at he
  omega

#print axioms genus_zero
#print axioms vertex_count_exact
#print axioms face_count_exact
end VariableSubdivision
