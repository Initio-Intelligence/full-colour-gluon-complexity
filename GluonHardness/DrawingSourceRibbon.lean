import GluonHardness.DrawingSelectedCoordinates
import GluonHardness.GraphRibbonCoordinates

/-! A genuine orthogonal drawing produces a genus-zero source ribbon by
selecting its finite-grid edges and suppressing precisely its route interiors.
The incidence premise excludes isolated declared vertices, which a dart-labeled
GraphRibbon cannot represent. It contains no rotation or Euler assumption. -/
noncomputable section
namespace SourceCountingReduction.DrawingSourceRibbon
open Cslib.Complexity VariableSubdivision DrawingSourceSubdivision

variable {G : Graph} {d : Graph.OrthogonalDrawing} {w h : Nat}

def subdivisionRibbon (hd : Graph.IsPlanarOrthogonalDrawing G d)
    (hf : Graph.drawingFits d (w+1) (h+1))
    (hi : Function.Surjective (Suppression.sourceLabel (sourceGraph hd))) :
    GraphRibbon (graph (sourceGraph hd) (extra G d)) :=
  GraphRibbonCoordinates.ribbon (DrawingGridRoutes.selectedRibbon hd hf)
    (DrawingSelectedCoordinates.darts hd hf)
    (GraphRibbonTransport.edgeDarts_flip _ _)
    (DrawingSelectedCoordinates.point hd hf) (DrawingSelectedCoordinates.targetPoint G d)
    (DrawingSelectedCoordinates.point_injective hd hf) (DrawingSelectedCoordinates.targetPoint_injective hd)
    (DrawingSelectedCoordinates.dart_left hd hf) (DrawingSelectedCoordinates.dart_right hd hf)
    (GraphRibbonCoordinates.subdivision_incident hi)

def ribbon (hd : Graph.IsPlanarOrthogonalDrawing G d)
    (hf : Graph.drawingFits d (w+1) (h+1))
    (hi : Function.Surjective (Suppression.sourceLabel (sourceGraph hd))) :
    GraphRibbon (sourceGraph hd) := Suppression.ribbon (subdivisionRibbon hd hf hi)

#print axioms subdivisionRibbon
#print axioms ribbon
end SourceCountingReduction.DrawingSourceRibbon
