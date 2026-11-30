import GluonHardness.CountingGlobalRibbonCuts
import GluonHardness.CountingCoarseTransfer

/-! The actual global rotation and its exact source-boundary face count.
The supported splice is transported through the proved physical cut embedding. -/
noncomputable section
namespace CountingGlobalRibbonSplice
open CountingGlobalRibbonCuts
open CoalitionRibbonSplice CombinatorialMap.EdgeInsertion
open SourceCountingReduction.ClauseRibbon PermutationFirstReturn
set_option backward.isDefEq.respectTransparency false

def selectedSplice (ι : Incidence N M) (r : Nat) (hr : 0<r) : Equiv.Perm (selected N M r) :=
  ((enumeration N M r hr).symm.trans (CountingCoarseBoundary.splice ι)).trans (enumeration N M r hr)

def splice (ι : Incidence N M) (r : Nat) (hr : 0<r) : Equiv.Perm (D N M r) :=
  (CountingCoarseBoundary.splice ι).extendDomain (enumeration N M r hr)

def rotation (ι : Incidence N M) (r : Nat) (hr : 0<r) : Equiv.Perm (D N M r) :=
  baseRotation N M r*(splice ι r hr)⁻¹

def boundary (ι : Incidence N M) (r : Nat) (hr : 0<r) : Equiv.Perm (D N M r) :=
  (rotation ι r hr)⁻¹*flip N M r

theorem selectedSplice_commutes (ι : Incidence N M) (r : Nat) (hr : 0<r) (q : CountingCoarseBoundary.Cut N M) :
    selectedSplice ι r hr (enumeration N M r hr q)=enumeration N M r hr (CountingCoarseBoundary.splice ι q) := by
  simp [selectedSplice]

theorem splice_selected (ι : Incidence N M) (r : Nat) (hr : 0<r) (x : selected N M r) :
    (selectedSplice ι r hr x).val=splice ι r hr x.val := by
  obtain ⟨q,rfl⟩ := (enumeration N M r hr).surjective x
  rw [selectedSplice_commutes]
  exact (Equiv.Perm.extendDomain_apply_image (CountingCoarseBoundary.splice ι) (enumeration N M r hr) q).symm

theorem splice_fixes (ι : Incidence N M) (r : Nat) (hr : 0<r) (x : D N M r) (hx : x∉selected N M r) :
    splice ι r hr x=x := Equiv.Perm.extendDomain_apply_not_subtype _ _ hx

theorem boundary_formula (ι : Incidence N M) (r : Nat) (hr : 0<r) :
    boundary ι r hr=splice ι r hr*baseFace N M r := by
  rw [boundary,rotation,mul_inv_rev,inv_inv,mul_assoc,base_boundary]

def productCycles {A B : Type*} [Fintype A] [Fintype B] (f : Equiv.Perm B) :
    SourceCountingReduction.ClauseRibbon.Cycles (Equiv.prodCongr (Equiv.refl A) f) ≃ A × SourceCountingReduction.ClauseRibbon.Cycles f :=
  orbitLabelEquiv _ (fun x=>(x.1,cycleMk f x.2)) (fun x=>(x.1,x.2.out))
    (by intro x; simp) (by intro x; exact Prod.ext rfl (Quotient.out_eq x.2)) (by
      intro x
      exact sameCycle_map f (Equiv.prodCongr (Equiv.refl A) f) (fun b=>(x.1,b)) (fun _=>rfl) (cycle_out f x.2))

theorem product_count {A B : Type*} [Fintype A] [Fintype B] (f : Equiv.Perm B) :
    orbitCount (Equiv.prodCongr (Equiv.refl A) f)=Fintype.card A*orbitCount f := by
  simpa only [orbitCount,SourceCountingReduction.ClauseRibbon.Cycles,Fintype.card_prod] using Fintype.card_congr (productCycles (A:=A) f)

theorem base_faces (N M r : Nat) (hr : 0<r) : orbitCount (baseFace N M r)=50*N+(40*r+25)*M := by
  rw [baseFace,CountingCoarseBoundary.orbitCount_sum,product_count,product_count]
  simp only [Fintype.card_fin]
  have hw : orbitCount CountingWheelCuts.face=50 := CountingWheelGraph.face_cycles
  have he : orbitCount (CountingLongEdgePorts.baseFace (2*r-1))=40*r+25 := by
    rw [CountingLongEdgePorts.baseFace,CountingRibbonMirror.face_count _ _
      (CountingLongEdgePorts.flip_involutive _),CountingLongEdgeRibbon.faces]
    omega
  rw [hw,he]
  ring

theorem faces (ι : Incidence N M) (r : Nat) (hr : 0<r) :
    orbitCount (boundary ι r hr)=49*N+(40*r+26)*M+orbitCount (sourceBoundary ι) := by
  rw [boundary_formula]
  apply CountingCoarseBoundary.expanded_faces ι r (baseFace N M r) (splice ι r hr)
    (selected N M r) (selectedSplice ι r hr) (splice_selected ι r hr) (splice_fixes ι r hr)
    (enumeration N M r hr)
  · intro q; exact (restrict_base N M r hr q).symm
  · intro q; exact (selectedSplice_commutes ι r hr q).symm
  · exact base_faces N M r hr

#print axioms faces
end CountingGlobalRibbonSplice
