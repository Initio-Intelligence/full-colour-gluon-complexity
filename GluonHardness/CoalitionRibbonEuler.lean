import GluonHardness.CoalitionRibbonVertices

/-! Global genus-zero preservation for the right-reversed coalition construction.
The source hypothesis is the Euler equation of its actual cubic dart rotation. -/
noncomputable section
namespace CoalitionRibbonSplice
open Color.MedialNetwork Color.RibbonEuler CombinatorialMap.EdgeInsertion

theorem standard_vertex_count {N M : Nat} (ι : Incidence N M) :
    vertexCycleCount (standardRotation ι)=orbitCount (rotation ι) := by
  exact (Fintype.card_congr (cycleTransport (dartEnumeration N M) (rotation ι)
    (standardRotation ι) (dartEnumeration_rotation ι))).symm

theorem standard_face_count {N M : Nat} (ι : Incidence N M) :
    boundaryCycleCount (standardRotation ι) (selected Finset.univ)=
      orbitCount (boundary ι) := by
  exact (Fintype.card_congr (cycleTransport (dartEnumeration N M) (boundary ι)
    (boundaryPermutation (standardRotation ι) (selected Finset.univ))
    (dartEnumeration_boundary ι))).symm

theorem standard_component_count {N M : Nat} (ι : Incidence N M) :
    componentCount (standardRotation ι) Finset.univ=Fintype.card (GlobalComponents ι) := by
  exact (Fintype.card_congr ((pairTransport (dartEnumeration N M) (rotation ι) (edgeFlip N M)
    (standardRotation ι) (edgeSwitch (fun _ => true)) (dartEnumeration_rotation ι)
    dartEnumeration_flip).trans (standardComponents (standardRotation ι)))).symm

theorem source_face_count {N M : Nat} (ι : Incidence N M) :
    boundaryCycleCount (sourceRotation ι) (selected Finset.univ)=orbitCount (sourceBoundary ι) := by
  change orbitCount (boundaryPermutation (sourceRotation ι) (selected Finset.univ))=_
  unfold boundaryPermutation sourceBoundary
  rw [edgeSwitch_full]

theorem genus_zero {N M : Nat} (ι : Incidence N M)
    (hsource : (vertexCycleCount (sourceRotation ι) : Int)-M+
      boundaryCycleCount (sourceRotation ι) (selected Finset.univ)=
      2*componentCount (sourceRotation ι) Finset.univ) :
    (vertexCycleCount (standardRotation ι) : Int)-(N*13+M*37)+
      boundaryCycleCount (standardRotation ι) (selected Finset.univ)=
      2*componentCount (standardRotation ι) Finset.univ := by
  have hlo := defect_nonneg (standardRotation ι) Finset.univ
  have hv := vertex_count_lower ι
  have hk := component_count_le ι
  have hf := face_count ι
  have hs := source_vertex_count ι
  change vertexCycleCount (sourceRotation ι)=N at hs
  rw [hs,source_face_count] at hsource
  unfold defect at hlo
  rw [standard_vertex_count,standard_face_count,standard_component_count] at hlo ⊢
  simp only [Finset.card_univ,Fintype.card_fin] at hlo
  omega

/-- The actual rotation has exactly one vertex cycle for each compiled vertex. -/
theorem vertex_count_exact {N M : Nat} (ι : Incidence N M)
    (hsource : (vertexCycleCount (sourceRotation ι) : Int)-M+
      boundaryCycleCount (sourceRotation ι) (selected Finset.univ)=
      2*componentCount (sourceRotation ι) Finset.univ) :
    orbitCount (rotation ι)=7*N+10*M := by
  have he := genus_zero ι hsource
  have hv := vertex_count_lower ι
  have hk := component_count_le ι
  have hf := face_count ι
  have hs := source_vertex_count ι
  change vertexCycleCount (sourceRotation ι)=N at hs
  rw [hs,source_face_count] at hsource
  rw [standard_vertex_count,standard_face_count,standard_component_count] at he
  omega

/-- The splicing preserves the actual number of connected components. -/
theorem component_count_exact {N M : Nat} (ι : Incidence N M)
    (hsource : (vertexCycleCount (sourceRotation ι) : Int)-M+
      boundaryCycleCount (sourceRotation ι) (selected Finset.univ)=
      2*componentCount (sourceRotation ι) Finset.univ) :
    componentCount (standardRotation ι) Finset.univ=componentCount (sourceRotation ι) Finset.univ := by
  have he := genus_zero ι hsource
  have hv := vertex_count_exact ι hsource
  have hf := face_count ι
  have hs := source_vertex_count ι
  change vertexCycleCount (sourceRotation ι)=N at hs
  rw [hs,source_face_count] at hsource
  rw [standard_vertex_count,standard_face_count,hv] at he
  omega

#print axioms genus_zero
#print axioms vertex_count_exact
#print axioms component_count_exact
end CoalitionRibbonSplice
