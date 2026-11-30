import GluonHardness.DrawingEndpointCoordinates
import GluonHardness.EncodedRibbonReindexTransport

/-! The executed endpoint table agrees with the drawing-derived source ribbon.
The supplied unit-route list is related to the drawing by exact entry equality. -/
noncomputable section
namespace SourceCountingReduction.DrawingEndpointTable
open Cslib.Complexity Cslib.Orthogonal VariableSubdivision DrawingSourceSubdivision
open Color.MedialNetwork DrawingEndpointRotation
variable {G : Graph} {d : Graph.OrthogonalDrawing} {w h : Nat}

def numericEquiv (w h : Nat) : Dart (Fintype.card (RectangularGrid.Edge w h)) ≃
    Fin (EncodedGridRotation.edgeCount w h*2) :=
  (RectangularGrid.enumeration w h).symm.trans (EncodedGridEnumeration.dartEquiv w h)

def indexSubset (hd : Graph.IsPlanarOrthogonalDrawing G d)
    (hf : Graph.drawingFits d (w+1) (h+1)) :
    Finset (Fin (EncodedGridRotation.edgeCount (w+1) (h+1)*2)) :=
  Finset.univ.filter (fun i => (numericEquiv (w+1) (h+1)).symm i∈endpoints hd hf)

def indexSelected (hd : Graph.IsPlanarOrthogonalDrawing G d)
    (hf : Graph.drawingFits d (w+1) (h+1)) : endpoints hd hf ≃ indexSubset hd hf where
  toFun x := ⟨numericEquiv (w+1) (h+1) x.val,by simpa only [indexSubset,Finset.mem_filter,
    Finset.mem_univ,true_and,Equiv.symm_apply_apply] using x.property⟩
  invFun x := ⟨(numericEquiv (w+1) (h+1)).symm x.val,by simpa only [indexSubset,Finset.mem_filter,
    Finset.mem_univ,true_and] using x.property⟩
  left_inv x := by apply Subtype.ext; exact Equiv.symm_apply_apply _ _
  right_inv x := by apply Subtype.ext; exact Equiv.apply_symm_apply _ _

def coordinateEquiv (hd : Graph.IsPlanarOrthogonalDrawing G d)
    (hf : Graph.drawingFits d (w+1) (h+1)) : Fin (G.2.length*2) ≃ indexSubset hd hf :=
  finProdFinEquiv.symm.trans ((endpointEquiv hd hf).trans (indexSelected hd hf))

theorem coordinate_rotation (hd : Graph.IsPlanarOrthogonalDrawing G d)
    (hf : Graph.drawingFits d (w+1) (h+1))
    (hi : Function.Surjective (Suppression.sourceLabel (sourceGraph hd))) (a : Dart G.2.length) :
    coordinateEquiv hd hf (finProdFinEquiv ((DrawingSourceRibbon.ribbon hd hf hi).rotation a))=
      PermutationFirstReturn.restrict (EncodedGridEnumeration.rotationPermutation (w+1) (h+1))
        (indexSubset hd hf) (coordinateEquiv hd hf (finProdFinEquiv a)) := by
  simp only [coordinateEquiv,Equiv.trans_apply,Equiv.symm_apply_apply]
  change indexSelected hd hf (endpoint hd hf ((DrawingSourceRibbon.ribbon hd hf hi).rotation a))=_
  rw [←endpoint_rotation hd hf hi]
  apply Subtype.ext
  exact EncodedRibbonReindex.restrict_transport (numericEquiv (w+1) (h+1)) _ _
    (fun a=>by simp [numericEquiv,RectangularGrid.standardRotation,EncodedGridEnumeration.rotationPermutation]) _ _
    (fun a=>by simp only [indexSubset,Finset.mem_filter,Finset.mem_univ,true_and,Equiv.symm_apply_apply]) _

theorem coordinates_length (routes : List Route) (hr : routes.length=G.2.length) :
    (EncodedDrawingEndpoints.coordinates w h routes).length=G.2.length*2 := by
  simp only [EncodedDrawingEndpoints.coordinates,List.length_map,List.length_range,hr]

theorem coordinates_lookup (hd : Graph.IsPlanarOrthogonalDrawing G d)
    (hf : Graph.drawingFits d (w+1) (h+1)) (routes : List Route) (hlen : routes.length=G.2.length)
    (hr : ∀i : Fin G.2.length,routes.getD i.val []=DrawingUnitRoutes.route G d i.val)
    (i : Fin (G.2.length*2)) :
    (EncodedDrawingEndpoints.coordinates (w+1) (h+1) routes).getD i.val 0=
      (coordinateEquiv hd hf i).val.val := by
  rw [List.getD_eq_getElem _ _ (by rw [coordinates_length routes hlen]; exact i.isLt)]
  simp only [EncodedDrawingEndpoints.coordinates,List.getElem_map,List.getElem_range]
  obtain ⟨a,rfl⟩ := finProdFinEquiv.surjective i
  simp only [coordinateEquiv,Equiv.trans_apply,Equiv.symm_apply_apply]
  exact DrawingEndpointCoordinates.endpoint_code hd hf routes hr a

theorem compile_lookup (hd : Graph.IsPlanarOrthogonalDrawing G d)
    (hf : Graph.drawingFits d (w+1) (h+1))
    (hi : Function.Surjective (Suppression.sourceLabel (sourceGraph hd)))
    (routes : List Route) (hlen : routes.length=G.2.length)
    (hr : ∀i : Fin G.2.length,routes.getD i.val []=DrawingUnitRoutes.route G d i.val)
    (i : Fin (G.2.length*2)) :
    (EncodedDrawingEndpoints.compile (w+1) (h+1) routes).getD i.val 0=
      (finProdFinEquiv ((DrawingSourceRibbon.ribbon hd hf hi).rotation (finProdFinEquiv.symm i))).val := by
  have hh := EncodedRibbonReindex.compile_lookup (indexSubset hd hf) (coordinateEquiv hd hf)
    (EncodedDrawingEndpoints.coordinates (w+1) (h+1) routes) (coordinates_length routes hlen)
    (coordinates_lookup hd hf routes hlen hr)
    (EncodedGridEnumeration.rotationPermutation (w+1) (h+1)) (EncodedGridRotation.compile (w+1) (h+1))
    (EncodedGridEnumeration.compile_length _ _) (EncodedGridEnumeration.compile_lookup _ _) i
  change (EncodedDrawingEndpoints.compile (w+1) (h+1) routes).getD i.val 0=_ at hh
  rw [hh]
  have hc := coordinate_rotation hd hf hi (finProdFinEquiv.symm i)
  simp only [Equiv.apply_symm_apply] at hc
  rw [←hc,Equiv.symm_apply_apply]

#print axioms coordinate_rotation
#print axioms compile_lookup
end SourceCountingReduction.DrawingEndpointTable
