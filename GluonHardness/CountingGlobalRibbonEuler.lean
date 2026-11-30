import GluonHardness.CountingGlobalRibbonComponents
import GluonHardness.CountingGlobalRibbonEnumeration
import GluonHardness.CoalitionRibbonEuler

/-! The numbered actual global rotation is genus zero whenever the supplied
cubic incidence rotation is genus zero. No output-planarity premise occurs. -/
noncomputable section
namespace CountingGlobalRibbonEuler
open CountingGlobalRibbonCuts CountingGlobalRibbonSplice CountingGlobalRibbonEnumeration
open CoalitionRibbonSplice CombinatorialMap.EdgeInsertion Color.MedialNetwork Color.RibbonEuler
set_option backward.isDefEq.respectTransparency false

def standardRotation (ι : Incidence N M) (r : Nat) (hr : 0<r) :
    Equiv.Perm (Dart (CountingGlobalGraphCore.edgeCount N M r)) :=
  ((dartEnumeration N M r).symm.trans (rotation ι r hr)).trans (dartEnumeration N M r)

theorem enumeration_rotation (ι : Incidence N M) (r : Nat) (hr : 0<r) (d : D N M r) :
    dartEnumeration N M r (rotation ι r hr d)=standardRotation ι r hr (dartEnumeration N M r d) := by
  simp [standardRotation]

theorem enumeration_flip (N M r : Nat) (d : D N M r) :
    dartEnumeration N M r (flip N M r d)=edgeSwitch (fun _=>true) (dartEnumeration N M r d) := by
  rcases d with ⟨v,e,s⟩|⟨e,(d|d)|d⟩
  · fin_cases s <;> rfl
  · rcases d with ⟨i,s⟩; fin_cases s <;> rfl
  · change (CountingGlobalGraphCore.edgeEnumeration N M r (.inr (.inr ((e,0),
        (CountingColorMixerStripGraph.dartEnumeration (2*r-1) (CountingColorMixerStrip.flip (2*r-1) d)).1))),
        (CountingColorMixerStripGraph.dartEnumeration (2*r-1) (CountingColorMixerStrip.flip (2*r-1) d)).2)=_
    rw [CountingColorMixerStripGraph.enumeration_flip]
    simp only [leftStrip,rightStrip]
    obtain ⟨i,s⟩ := CountingColorMixerStripGraph.dartEnumeration (2*r-1) d
    fin_cases s <;> rfl
  · change (CountingGlobalGraphCore.edgeEnumeration N M r (.inr (.inr ((e,1),
        (CountingColorMixerStripGraph.dartEnumeration (2*r-1) (CountingColorMixerStrip.flip (2*r-1) d)).1))),
        (CountingColorMixerStripGraph.dartEnumeration (2*r-1) (CountingColorMixerStrip.flip (2*r-1) d)).2)=_
    rw [CountingColorMixerStripGraph.enumeration_flip]
    simp only [leftStrip,rightStrip]
    obtain ⟨i,s⟩ := CountingColorMixerStripGraph.dartEnumeration (2*r-1) d
    fin_cases s <;> rfl

theorem enumeration_boundary (ι : Incidence N M) (r : Nat) (hr : 0<r) (d : D N M r) :
    dartEnumeration N M r (boundary ι r hr d)=
      boundaryPermutation (standardRotation ι r hr) (Color.RibbonEuler.selected Finset.univ) (dartEnumeration N M r d) := by
  change dartEnumeration N M r ((rotation ι r hr).symm (flip N M r d))=
    dartEnumeration N M r ((rotation ι r hr).symm ((dartEnumeration N M r).symm
      (edgeSwitch (Color.RibbonEuler.selected Finset.univ) (dartEnumeration N M r d))))
  rw [edgeSwitch_full,←enumeration_flip,Equiv.symm_apply_apply]

theorem standard_vertices (ι : Incidence N M) (r : Nat) (hr : 0<r) :
    vertexCycleCount (standardRotation ι r hr)=7*N+(24*r+10)*M := by
  have h := Fintype.card_congr (cycleTransport (dartEnumeration N M r) (rotation ι r hr)
    (standardRotation ι r hr) (enumeration_rotation ι r hr))
  exact h.symm.trans (CountingGlobalRibbonVertices.vertices ι r hr)

theorem standard_faces (ι : Incidence N M) (r : Nat) (hr : 0<r) :
    boundaryCycleCount (standardRotation ι r hr) (Color.RibbonEuler.selected Finset.univ)=
      49*N+(40*r+26)*M+orbitCount (sourceBoundary ι) := by
  have h := Fintype.card_congr (cycleTransport (dartEnumeration N M r) (boundary ι r hr)
    (boundaryPermutation (standardRotation ι r hr) (Color.RibbonEuler.selected Finset.univ))
    (enumeration_boundary ι r hr))
  exact h.symm.trans (CountingGlobalRibbonSplice.faces ι r hr)

theorem standard_components (ι : Incidence N M) (r : Nat) (hr : 0<r) :
    componentCount (standardRotation ι r hr) Finset.univ=
      Fintype.card (CountingGlobalRibbonComponents.Components ι r hr) := by
  exact (Fintype.card_congr ((pairTransport (dartEnumeration N M r) (rotation ι r hr) (flip N M r)
    (standardRotation ι r hr) (edgeSwitch (fun _=>true)) (enumeration_rotation ι r hr)
    (enumeration_flip N M r)).trans (standardComponents (standardRotation ι r hr)))).symm

theorem edges (N M r : Nat) (hr : 0<r) : CountingGlobalGraphCore.edgeCount N M r=55*N+(64*r+37)*M := by
  rw [CountingGlobalGraphCore.edgeCount,CountingColorMixerStripGraph.edgeCount_eq]
  have h : 2*r-1+1=2*r := by omega
  rw [h]; ring

theorem genus_zero (ι : Incidence N M) (r : Nat) (hr : 0<r)
    (hsource : (vertexCycleCount (sourceRotation ι) : Int)-M+
      boundaryCycleCount (sourceRotation ι) (Color.RibbonEuler.selected Finset.univ)=
      2*componentCount (sourceRotation ι) Finset.univ) :
    (vertexCycleCount (standardRotation ι r hr) : Int)-CountingGlobalGraphCore.edgeCount N M r+
      boundaryCycleCount (standardRotation ι r hr) (Color.RibbonEuler.selected Finset.univ)=
      2*componentCount (standardRotation ι r hr) Finset.univ := by
  have hlo := defect_nonneg (standardRotation ι r hr) Finset.univ
  have hk := CountingGlobalRibbonComponents.component_count_le ι r hr
  have hs := source_vertex_count ι
  change vertexCycleCount (sourceRotation ι)=N at hs
  rw [hs,source_face_count] at hsource
  unfold defect at hlo
  simp only [Finset.card_univ,Fintype.card_fin] at hlo
  rw [standard_vertices,standard_faces,standard_components,edges N M r hr] at hlo ⊢
  push_cast at hlo ⊢
  have ha : (7*(N: Int)+(24*r+10)*M)-(55*N+(64*r+37)*M)+
      (49*N+(40*r+26)*M+orbitCount (sourceBoundary ι))=N-M+orbitCount (sourceBoundary ι) := by ring
  rw [ha]
  have hb : 2*(Fintype.card (CountingGlobalRibbonComponents.Components ι r hr):Int)+(55*N+(64*r+37)*M)-
      (7*N+(24*r+10)*M)-
      (49*N+(40*r+26)*M+orbitCount (sourceBoundary ι))=
      2*(Fintype.card (CountingGlobalRibbonComponents.Components ι r hr):Int)-
      (N-M+orbitCount (sourceBoundary ι)) := by ring
  rw [hb] at hlo
  omega

#print axioms genus_zero
end CountingGlobalRibbonEuler
