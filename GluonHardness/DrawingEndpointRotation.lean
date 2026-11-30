import GluonHardness.DrawingSourceRibbon
import GluonHardness.FirstReturnStableSubset

/-! The full-grid first return on the original source endpoints is exactly
the source rotation obtained by suppressing the selected route interiors. -/
noncomputable section
namespace SourceCountingReduction.DrawingEndpointRotation
open Cslib.Complexity VariableSubdivision DrawingSourceSubdivision
open Color.MedialNetwork
variable {G : Graph} {d : Graph.OrthogonalDrawing} {w h : Nat}

def selected (hd : Graph.IsPlanarOrthogonalDrawing G d)
    (hf : Graph.drawingFits d (w+1) (h+1)) (a : Dart G.2.length) :
    RibbonEdgeDeletion.selectedDarts (DrawingGridRoutes.selectedEdges hd hf) :=
  (RibbonEdgeDeletion.enumeration (DrawingGridRoutes.selectedEdges hd hf)).symm
    (DrawingSelectedCoordinates.darts hd hf (rawEnumeration (extra G d) (oldDart (extra G d) a)))

theorem selected_injective (hd : Graph.IsPlanarOrthogonalDrawing G d)
    (hf : Graph.drawingFits d (w+1) (h+1)) : Function.Injective (selected hd hf) :=
  (RibbonEdgeDeletion.enumeration _).symm.injective.comp
    ((DrawingSelectedCoordinates.darts hd hf).injective.comp
      ((rawEnumeration _).injective.comp Suppression.oldDart_injective))

theorem selected_rotation (hd : Graph.IsPlanarOrthogonalDrawing G d)
    (hf : Graph.drawingFits d (w+1) (h+1))
    (hi : Function.Surjective (Suppression.sourceLabel (sourceGraph hd))) (a : Dart G.2.length) :
    PermutationFirstReturn.restrict (RectangularGrid.standardRotation (w+1) (h+1))
      (RibbonEdgeDeletion.selectedDarts (DrawingGridRoutes.selectedEdges hd hf)) (selected hd hf a)=
        selected hd hf ((DrawingSourceRibbon.ribbon hd hf hi).rotation a) := by
  apply (RibbonEdgeDeletion.enumeration _).injective
  rw [←RibbonEdgeDeletion.rawRotation, RibbonEdgeDeletion.enumeration_rotation]
  simp only [selected,Equiv.apply_symm_apply]
  have hs := congrArg (rawEnumeration (extra G d))
    (Suppression.sourceRotation_spec (DrawingSourceRibbon.subdivisionRibbon hd hf hi) a)
  rw [Suppression.lifted_commutes] at hs
  have ht := congrArg (DrawingSelectedCoordinates.darts hd hf) hs
  change DrawingSelectedCoordinates.darts hd hf
    (GraphRibbonTransport.rotation (DrawingGridRoutes.selectedRibbon hd hf).rotation
      (DrawingSelectedCoordinates.darts hd hf) (rawEnumeration (extra G d) (oldDart (extra G d) a)))=_ at ht
  rw [GraphRibbonTransport.rotation_commutes] at ht
  exact ht

def endpoints (hd : Graph.IsPlanarOrthogonalDrawing G d)
    (hf : Graph.drawingFits d (w+1) (h+1)) :
    Finset (Dart (Fintype.card (RectangularGrid.Edge (w+1) (h+1)))) :=
  Finset.univ.image (fun a => (selected hd hf a).val)

theorem endpoints_subset (hd : Graph.IsPlanarOrthogonalDrawing G d)
    (hf : Graph.drawingFits d (w+1) (h+1)) :
    endpoints hd hf ⊆ RibbonEdgeDeletion.selectedDarts (DrawingGridRoutes.selectedEdges hd hf) := by
  intro x hx
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
  exact (selected hd hf a).property

def endpoint (hd : Graph.IsPlanarOrthogonalDrawing G d)
    (hf : Graph.drawingFits d (w+1) (h+1)) (a : Dart G.2.length) : endpoints hd hf :=
  ⟨(selected hd hf a).val, Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩⟩

def endpointEquiv (hd : Graph.IsPlanarOrthogonalDrawing G d)
    (hf : Graph.drawingFits d (w+1) (h+1)) : Dart G.2.length ≃ endpoints hd hf :=
  Equiv.ofBijective (endpoint hd hf) ⟨by
    intro a b he
    apply selected_injective hd hf
    apply Subtype.ext
    exact congrArg (fun x : endpoints hd hf => x.val) he, by
    intro x
    obtain ⟨a,_,ha⟩ := Finset.mem_image.mp x.property
    exact ⟨a,Subtype.ext ha⟩⟩

theorem endpoint_rotation (hd : Graph.IsPlanarOrthogonalDrawing G d)
    (hf : Graph.drawingFits d (w+1) (h+1))
    (hi : Function.Surjective (Suppression.sourceLabel (sourceGraph hd))) (a : Dart G.2.length) :
    PermutationFirstReturn.restrict (RectangularGrid.standardRotation (w+1) (h+1))
      (endpoints hd hf) (endpoint hd hf a)=
        endpoint hd hf ((DrawingSourceRibbon.ribbon hd hf hi).rotation a) := by
  apply PermutationFirstReturn.restrict_subset_step _ _ _ (endpoints_subset hd hf)
  exact selected_rotation hd hf hi a

#print axioms selected_rotation
#print axioms endpoint_rotation
end SourceCountingReduction.DrawingEndpointRotation
