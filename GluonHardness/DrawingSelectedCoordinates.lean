import GluonHardness.DrawingSourceSubdivision
import GluonHardness.GraphRibbonTransport

/-! Coordinates of the actual selected-grid ribbon, including its finite
vertex and edge enumerations. -/
noncomputable section
namespace SourceCountingReduction.DrawingSelectedCoordinates
open Cslib.Complexity Cslib.Orthogonal DrawingGridRoutes DrawingGridEdges
open VariableSubdivision SubdivisionInterpolation Color.MedialNetwork

variable {G : Graph} {d : Graph.OrthogonalDrawing} {w h : Nat}

theorem gridPoint_injective : Function.Injective (@gridPoint w h) := by
  rintro ⟨a,b⟩ ⟨c,f⟩ he
  have hx := congrArg Prod.fst he
  have hy := congrArg Prod.snd he
  apply Prod.ext <;> apply Fin.ext <;> dsimp [gridPoint] at * <;> omega

def point (hd : Graph.IsPlanarOrthogonalDrawing G d)
    (hf : Graph.drawingFits d (w+1) (h+1))
    (v : Fin (RibbonEdgeDeletion.activeVertices (RectangularGrid.graphRibbon w h) (selectedEdges hd hf)).card) :
    Point :=
  gridPoint ((RectangularGrid.vertexIndex (w+1) (h+1)).symm
    ((RibbonEdgeDeletion.vertexIndex (RectangularGrid.graphRibbon w h) (selectedEdges hd hf)).symm v).val)

theorem point_injective (hd : Graph.IsPlanarOrthogonalDrawing G d)
    (hf : Graph.drawingFits d (w+1) (h+1)) : Function.Injective (point hd hf) :=
  gridPoint_injective.comp ((RectangularGrid.vertexIndex (w+1) (h+1)).symm.injective.comp
    (Subtype.val_injective.comp (RibbonEdgeDeletion.vertexIndex
      (RectangularGrid.graphRibbon w h) (selectedEdges hd hf)).symm.injective))

theorem point_left (hd : Graph.IsPlanarOrthogonalDrawing G d)
    (hf : Graph.drawingFits d (w+1) (h+1)) (a : DrawingSubdivisionEdges.Edge G d) :
    point hd hf ((selectedRibbon hd hf).label
      (RibbonEdgeDeletion.edgeIndex (selectedEdges hd hf) (DrawingGridRoutes.edgeEquiv hd hf a),0))=
    gridPoint (RectangularGrid.vertex ((sourceDart hd hf a).1,0)) := by
  change gridPoint ((RectangularGrid.vertexIndex (w+1) (h+1)).symm
    ((RibbonEdgeDeletion.vertexIndex _ _).symm ((RibbonEdgeDeletion.graph _ _).left _)).val)=_
  rw [RibbonEdgeDeletion.left_original]
  simp [RectangularGrid.graph,DrawingGridRoutes.edgeEquiv,sourceIndex]

theorem point_right (hd : Graph.IsPlanarOrthogonalDrawing G d)
    (hf : Graph.drawingFits d (w+1) (h+1)) (a : DrawingSubdivisionEdges.Edge G d) :
    point hd hf ((selectedRibbon hd hf).label
      (RibbonEdgeDeletion.edgeIndex (selectedEdges hd hf) (DrawingGridRoutes.edgeEquiv hd hf a),1))=
    gridPoint (RectangularGrid.vertex ((sourceDart hd hf a).1,1)) := by
  change gridPoint ((RectangularGrid.vertexIndex (w+1) (h+1)).symm
    ((RibbonEdgeDeletion.vertexIndex _ _).symm ((RibbonEdgeDeletion.graph _ _).right _)).val)=_
  rw [RibbonEdgeDeletion.right_original]
  simp [RectangularGrid.graph,DrawingGridRoutes.edgeEquiv,sourceIndex]

def edges (hd : Graph.IsPlanarOrthogonalDrawing G d)
    (hf : Graph.drawingFits d (w+1) (h+1)) :
    Fin (Fintype.card (Edges (DrawingSourceSubdivision.extra G d))) ≃ Fin (selectedEdges hd hf).card :=
  (edgeEnumeration (DrawingSourceSubdivision.extra G d)).symm.trans
    ((DrawingSourceSubdivision.edgeEquiv hd).trans
      ((DrawingGridRoutes.edgeEquiv hd hf).trans (RibbonEdgeDeletion.edgeIndex _)))

def reverse (hd : Graph.IsPlanarOrthogonalDrawing G d)
    (hf : Graph.drawingFits d (w+1) (h+1))
    (i : Fin (Fintype.card (Edges (DrawingSourceSubdivision.extra G d)))) : Bool :=
  decide ((sourceDart hd hf (DrawingSourceSubdivision.edgeEquiv hd
    ((edgeEnumeration (DrawingSourceSubdivision.extra G d)).symm i))).2=1)

def darts (hd : Graph.IsPlanarOrthogonalDrawing G d)
    (hf : Graph.drawingFits d (w+1) (h+1)) :
    Dart (Fintype.card (Edges (DrawingSourceSubdivision.extra G d))) ≃ Dart (selectedEdges hd hf).card :=
  GraphRibbonTransport.edgeDarts (edges hd hf) (reverse hd hf)

def targetPoint (G : Graph) (d : Graph.OrthogonalDrawing)
    (v : Fin (Fintype.card (Vertices G.1.length (DrawingSourceSubdivision.extra G d)))) : Point :=
  DrawingSourceSubdivision.point G d ((vertexEnumeration (DrawingSourceSubdivision.extra G d)).symm v)

theorem targetPoint_injective (hd : Graph.IsPlanarOrthogonalDrawing G d) :
    Function.Injective (targetPoint G d) :=
  (DrawingSourceSubdivision.point_injective hd).comp (vertexEnumeration _).symm.injective

theorem dart_left (hd : Graph.IsPlanarOrthogonalDrawing G d)
    (hf : Graph.drawingFits d (w+1) (h+1))
    (i : Fin (Fintype.card (Edges (DrawingSourceSubdivision.extra G d)))) :
    point hd hf ((selectedRibbon hd hf).label (darts hd hf (i,0)))=
      targetPoint G d ((graph (DrawingSourceSubdivision.sourceGraph hd) (DrawingSourceSubdivision.extra G d)).left i) := by
  obtain ⟨a,rfl⟩ := (edgeEnumeration (DrawingSourceSubdivision.extra G d)).surjective i
  rw [darts,GraphRibbonTransport.edgeDarts_apply]
  simp only [edges,Equiv.trans_apply,Equiv.symm_apply_apply]
  have ht : targetPoint G d ((graph (DrawingSourceSubdivision.sourceGraph hd) (DrawingSourceSubdivision.extra G d)).left
      (edgeEnumeration _ a))=(DrawingSubdivisionEdges.endpoints G d (DrawingSourceSubdivision.edgeEquiv hd a)).1 := by
    simpa [targetPoint,graph] using DrawingSourceSubdivision.edgeEquiv_left hd a
  rw [ht]
  have hs := sourceDart_left hd hf (DrawingSourceSubdivision.edgeEquiv hd a)
  generalize he : (sourceDart hd hf (DrawingSourceSubdivision.edgeEquiv hd a)).2=s at *
  fin_cases s
  · change (sourceDart hd hf (DrawingSourceSubdivision.edgeEquiv hd a)).2=0 at he
    simp only [reverse,Equiv.symm_apply_apply,he,Fin.zero_ne_one,decide_false,Bool.false_eq_true,ite_false]
    rw [point_left]
    simpa only [←he,Prod.mk.eta] using hs
  · change (sourceDart hd hf (DrawingSourceSubdivision.edgeEquiv hd a)).2=1 at he
    simp only [reverse,Equiv.symm_apply_apply,he,decide_true,ite_true,Equiv.swap_apply_left]
    rw [point_right]
    simpa only [←he,Prod.mk.eta] using hs

theorem dart_right (hd : Graph.IsPlanarOrthogonalDrawing G d)
    (hf : Graph.drawingFits d (w+1) (h+1))
    (i : Fin (Fintype.card (Edges (DrawingSourceSubdivision.extra G d)))) :
    point hd hf ((selectedRibbon hd hf).label (darts hd hf (i,1)))=
      targetPoint G d ((graph (DrawingSourceSubdivision.sourceGraph hd) (DrawingSourceSubdivision.extra G d)).right i) := by
  obtain ⟨a,rfl⟩ := (edgeEnumeration (DrawingSourceSubdivision.extra G d)).surjective i
  rw [darts,GraphRibbonTransport.edgeDarts_apply]
  simp only [edges,Equiv.trans_apply,Equiv.symm_apply_apply]
  have ht : targetPoint G d ((graph (DrawingSourceSubdivision.sourceGraph hd) (DrawingSourceSubdivision.extra G d)).right
      (edgeEnumeration _ a))=(DrawingSubdivisionEdges.endpoints G d (DrawingSourceSubdivision.edgeEquiv hd a)).2 := by
    simpa [targetPoint,graph] using DrawingSourceSubdivision.edgeEquiv_right hd a
  rw [ht]
  have hs := sourceDart_right hd hf (DrawingSourceSubdivision.edgeEquiv hd a)
  generalize he : (sourceDart hd hf (DrawingSourceSubdivision.edgeEquiv hd a)).2=s at *
  fin_cases s
  · change (sourceDart hd hf (DrawingSourceSubdivision.edgeEquiv hd a)).2=0 at he
    simp only [reverse,Equiv.symm_apply_apply,he,Fin.zero_ne_one,decide_false,Bool.false_eq_true,ite_false]
    rw [point_right]
    simpa only [RectangularGrid.flip,Equiv.prodCongr_apply,Prod.map_def,Equiv.refl_apply,he,Equiv.swap_apply_left] using hs
  · change (sourceDart hd hf (DrawingSourceSubdivision.edgeEquiv hd a)).2=1 at he
    simp only [reverse,Equiv.symm_apply_apply,he,decide_true,ite_true,Equiv.swap_apply_right]
    rw [point_left]
    simpa only [RectangularGrid.flip,Equiv.prodCongr_apply,Prod.map_def,Equiv.refl_apply,he,Equiv.swap_apply_right] using hs

#print axioms point_injective
#print axioms dart_left
#print axioms dart_right
end SourceCountingReduction.DrawingSelectedCoordinates
