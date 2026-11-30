import GluonHardness.CountingGlobalRibbonSplice
import GluonHardness.CountingCoarseVertices

/-! Exact vertex count of the actual supported rotation. The cut points lie in
pairwise distinct pre-splice vertex cycles; no Euler or planarity premise is used. -/
noncomputable section
namespace CountingGlobalRibbonVertices
open CountingGlobalRibbonCuts CountingGlobalRibbonSplice
open CombinatorialMap.EdgeInsertion CoalitionRibbonSplice PermutationFirstReturn
open SourceCountingReduction.ClauseRibbon
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

abbrev BaseVertex (N M r : Nat) := (Fin N × Fin 7) ⊕ (Fin M × CountingLongEdgeLabels.Vertex r)

def baseLabel (N M r : Nat) (hr : 0<r) : D N M r → BaseVertex N M r :=
  Sum.elim (fun x=>.inl (x.1,CountingWheelGraph.vertexLabel x.2))
    (fun x=>.inr (x.1,CountingLongEdgeLabels.label r hr x.2))

theorem base_invariant (N M r : Nat) (hr : 0<r) (d : D N M r) :
    baseLabel N M r hr (baseRotation N M r d)=baseLabel N M r hr d := by
  rcases d with ⟨v,d⟩|⟨e,d⟩
  · exact congrArg (fun a=>Sum.inl (v,a)) ((show ∀d,CountingWheelGraph.vertexLabel
      (CountingWheelGraph.rotation d)=CountingWheelGraph.vertexLabel d by decide +kernel) d)
  · have h := CountingLongEdgeLabels.invariant r hr ((CountingLongEdgeRibbon.rotation (2*r-1)).symm d)
    rw [Equiv.apply_symm_apply] at h
    exact congrArg (fun a=>Sum.inr (e,a)) h.symm

theorem cut_label_injective (N M r : Nat) (hr : 0<r) :
    Function.Injective (fun q=>baseLabel N M r hr (localMap N M r q)) := by
  rintro (⟨v,p⟩|⟨e,i⟩) (⟨w,q⟩|⟨f,j⟩) hh
  · change Sum.inl (v,CountingWheelGraph.vertexLabel (CountingWheelCuts.cut p))=
      Sum.inl (w,CountingWheelGraph.vertexLabel (CountingWheelCuts.cut q)) at hh
    rw [CountingWheelCuts.cut_label,CountingWheelCuts.cut_label] at hh
    have hv := congrArg Prod.fst (Sum.inl.inj hh)
    have hp := congrArg Prod.snd (Sum.inl.inj hh)
    have hi : Function.Injective CoalitionLocalGadget.corner := by decide +kernel
    exact congrArg Sum.inl (Prod.ext hv (hi hp))
  · cases hh
  · cases hh
  · change Sum.inr (e,CountingLongEdgeLabels.label r hr (CountingLongEdgePorts.cut (2*r-1) i))=
      Sum.inr (f,CountingLongEdgeLabels.label r hr (CountingLongEdgePorts.cut (2*r-1) j)) at hh
    rw [CountingLongEdgePorts.cut_label,CountingLongEdgePorts.cut_label] at hh
    have he := congrArg Prod.fst (Sum.inr.inj hh)
    have hi := congrArg Prod.snd (Sum.inr.inj hh)
    have hinj : Function.Injective (fun i : Fin 4=>(Sum.inr ((CountingLongEdgePorts.codeVertex i).1,
        Sum.inl (CountingLongEdgePorts.codeVertex i).2) : CountingLongEdgeLabels.Vertex r)) := by
      intro i j
      fin_cases i <;> fin_cases j <;> simp [CountingLongEdgePorts.codeVertex]
    exact congrArg Sum.inr (Prod.ext he (hinj hi))

theorem selected_label_injective (N M r : Nat) (hr : 0<r) :
    Function.Injective (fun x : selected N M r=>baseLabel N M r hr x.val) := by
  intro x y h
  obtain ⟨a,rfl⟩ := (localEnumeration N M r hr).surjective x
  obtain ⟨b,rfl⟩ := (localEnumeration N M r hr).surjective y
  exact congrArg (localEnumeration N M r hr) (cut_label_injective N M r hr h)

theorem restrict_vertices (N M r : Nat) (hr : 0<r) :
    restrict (baseRotation N M r) (selected N M r)=1 := by
  apply Equiv.ext
  intro x
  apply selected_label_injective N M r hr
  exact (congrArg (CountingColorMixerLabels.cycleLabel (baseRotation N M r)
    (baseLabel N M r hr) (base_invariant N M r hr))
    (Quotient.sound (step_sameCycle (baseRotation N M r) (selected N M r) x))).symm

theorem identity_cycles {A : Type*} [Fintype A] : orbitCount (1 : Equiv.Perm A)=Fintype.card A :=
  Fintype.card_congr (orbitLabelEquiv _ id id (fun _=>rfl) (fun _=>rfl)
    (fun x=>Equiv.Perm.SameCycle.refl _ x))

theorem base_vertices (N M r : Nat) (hr : 0<r) :
    orbitCount (baseRotation N M r)=7*N+(24*r+14)*M := by
  rw [CountingGlobalRibbonCuts.baseRotation,CountingCoarseBoundary.orbitCount_sum,product_count,product_count]
  have hw : orbitCount CountingWheelGraph.rotation=7 := CountingWheelGraph.vertex_cycles
  have he : orbitCount (CountingLongEdgePorts.baseRotation (2*r-1))=24*r+14 := by
    rw [CountingLongEdgePorts.baseRotation,CountingRibbonMirror.orbitCount_inverse,CountingLongEdgeRibbon.vertices]
    omega
  simp only [Fintype.card_fin,hw,he]
  ring

theorem vertices (ι : Incidence N M) (r : Nat) (hr : 0<r) :
    orbitCount (rotation ι r hr)=7*N+(24*r+10)*M := by
  have hs := Fintype.card_congr (cycleTransport (enumeration N M r hr)
    (CountingCoarseBoundary.splice ι) (selectedSplice ι r hr)
    (fun q=>(selectedSplice_commutes ι r hr q).symm))
  change orbitCount (CountingCoarseBoundary.splice ι)=orbitCount (selectedSplice ι r hr) at hs
  rw [CountingCoarseBoundary.splice_cycles] at hs
  have hc : Fintype.card (selected N M r)=3*N+4*M :=
    (Fintype.card_congr (enumeration N M r hr)).symm.trans (CountingCoarseBoundary.card_cut N M)
  have hb := PermutationFirstReturn.cycle_count (baseRotation N M r)⁻¹ (selected N M r)
  have hp := CountingSupportedSplice.cycle_count (baseRotation N M r)⁻¹ (splice ι r hr)
    (selected N M r) (selectedSplice ι r hr) (splice_selected ι r hr) (splice_fixes ι r hr)
  have hi : restrict (baseRotation N M r)⁻¹ (selected N M r)=1 := by
    change restrict (baseRotation N M r).symm (selected N M r)=1
    rw [restrict_symm,restrict_vertices N M r hr]; rfl
  rw [hi,mul_one,←hs] at hp
  rw [CountingRibbonMirror.orbitCount_inverse,base_vertices N M r hr,hi,identity_cycles,hc] at hb
  have he : splice ι r hr*(baseRotation N M r)⁻¹=(rotation ι r hr)⁻¹ := by
    rw [CountingGlobalRibbonSplice.rotation,mul_inv_rev,inv_inv]
  rw [he,CountingRibbonMirror.orbitCount_inverse] at hp
  have ha : (24*r+14)*M=(24*r+10)*M+4*M := by ring
  rw [ha] at hb
  omega

#print axioms vertices
end CountingGlobalRibbonVertices
