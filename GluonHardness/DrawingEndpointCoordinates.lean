import GluonHardness.DrawingEndpointRotation
import GluonHardness.EncodedGridCorrect
import GluonHardness.EncodedDrawingEndpoints

/-! Literal endpoint grid codes from the actual ordered unit routes. -/
noncomputable section
namespace SourceCountingReduction.DrawingEndpointCoordinates
open Cslib.Complexity Cslib.Orthogonal VariableSubdivision DrawingSourceSubdivision
open Color.MedialNetwork DrawingGridRoutes DrawingGridEdges
variable {G : Graph} {d : Graph.OrthogonalDrawing} {w h : Nat}

theorem raw_selected (hd : Graph.IsPlanarOrthogonalDrawing G d)
    (hf : Graph.drawingFits d (w+1) (h+1)) (a : Edges (extra G d)) (s : Fin 2) :
    (RectangularGrid.enumeration (w+1) (h+1)).symm
      ((RibbonEdgeDeletion.enumeration (selectedEdges hd hf)).symm
        (DrawingSelectedCoordinates.darts hd hf (rawEnumeration (extra G d) (a,s)))).val=
    if s=0 then sourceDart hd hf (DrawingSourceSubdivision.edgeEquiv hd a)
    else RectangularGrid.flip (w+1) (h+1) (sourceDart hd hf (DrawingSourceSubdivision.edgeEquiv hd a)) := by
  change (RectangularGrid.enumeration (w+1) (h+1)).symm
    ((RibbonEdgeDeletion.enumeration (selectedEdges hd hf)).symm
      (DrawingSelectedCoordinates.darts hd hf (edgeEnumeration (extra G d) a,s))).val=_
  rw [DrawingSelectedCoordinates.darts,GraphRibbonTransport.edgeDarts_apply]
  simp only [DrawingSelectedCoordinates.edges,Equiv.trans_apply,Equiv.symm_apply_apply]
  change ((Fintype.equivFin _).symm
    (((RibbonEdgeDeletion.edgeIndex _).symm ((RibbonEdgeDeletion.edgeIndex _)
      (DrawingGridRoutes.edgeEquiv hd hf (DrawingSourceSubdivision.edgeEquiv hd a)))).val),_)=_
  rw [Equiv.symm_apply_apply]
  change ((Fintype.equivFin _).symm ((Fintype.equivFin _)
    (sourceDart hd hf (DrawingSourceSubdivision.edgeEquiv hd a)).1),_)=_
  rw [Equiv.symm_apply_apply]
  simp only [DrawingSelectedCoordinates.reverse,Equiv.symm_apply_apply]
  generalize he : sourceDart hd hf (DrawingSourceSubdivision.edgeEquiv hd a)=b
  rcases b with ⟨b,t⟩
  fin_cases s <;> fin_cases t <;> simp [RectangularGrid.flip] <;> rfl

theorem point_grid {w h : Nat} (a : RectangularGrid.Vertex w h) :
    EncodedDrawingEndpoints.point w h (gridPoint a)=(a.1.val,a.2.val) := by
  have hx : a.1.val≤w := by have := a.1.isLt; omega
  have hy : a.2.val≤h := by have := a.2.isLt; omega
  simp [EncodedDrawingEndpoints.point,gridPoint,Nat.min_eq_right hx,Nat.min_eq_right hy]

theorem segment_grid {w h : Nat} (a b : RectangularGrid.Vertex w h)
    (hu : Cslib.Orthogonal.length (gridPoint a) (gridPoint b)=1) :
    EncodedDrawingEndpoints.segment w h (gridPoint a) (gridPoint b)=
      (EncodedGridEnumeration.dartEquiv w h (unitDart a b hu)).val := by
  simp only [EncodedDrawingEndpoints.segment,point_grid]
  unfold EncodedDrawingEndpoints.unit unitDart
  split_ifs <;> simp only [EncodedGridEnumeration.dart_horizontal,EncodedGridEnumeration.dart_vertical] <;> rfl

theorem segment_source (hd : Graph.IsPlanarOrthogonalDrawing G d)
    (hf : Graph.drawingFits d w h) (a : DrawingSubdivisionEdges.Edge G d) :
    EncodedDrawingEndpoints.segment w h (DrawingSubdivisionEdges.endpoints G d a).1
      (DrawingSubdivisionEdges.endpoints G d a).2=
      (EncodedGridEnumeration.dartEquiv w h (sourceDart hd hf a)).val := by
  have hh := segment_grid
    (gridVertex w h (DrawingSubdivisionEdges.endpoints G d a).1 (endpoints_bounds hd hf a).1)
    (gridVertex w h (DrawingSubdivisionEdges.endpoints G d a).2 (endpoints_bounds hd hf a).2)
    (by rw [gridPoint_gridVertex,gridPoint_gridVertex]; exact DrawingSubdivisionEdges.endpoints_unit hd a)
  simpa only [gridPoint_gridVertex,sourceDart] using hh

theorem endpoint_code (hd : Graph.IsPlanarOrthogonalDrawing G d)
    (hf : Graph.drawingFits d (w+1) (h+1)) (routes : List Route)
    (hr : ∀i : Fin G.2.length,routes.getD i.val []=DrawingUnitRoutes.route G d i.val)
    (a : Dart G.2.length) :
    EncodedDrawingEndpoints.endpoint (w+1) (h+1) routes (finProdFinEquiv a).val=
      (EncodedGridEnumeration.dartEquiv (w+1) (h+1)
        ((RectangularGrid.enumeration (w+1) (h+1)).symm (DrawingEndpointRotation.selected hd hf a).val)).val := by
  rcases a with ⟨i,s⟩
  have hdiv : (finProdFinEquiv (i,s)).val/2=i.val := by
    simp only [finProdFinEquiv,Equiv.coe_fn_mk]; omega
  have hmod : (finProdFinEquiv (i,s)).val%2=s.val := by
    simp only [finProdFinEquiv,Equiv.coe_fn_mk]; omega
  have hl := DrawingSourceSubdivision.route_length hd i
  unfold EncodedDrawingEndpoints.endpoint EncodedDrawingEndpoints.routeEndpoint EncodedDrawingEndpoints.ends
  rw [hdiv,hr,hmod]
  fin_cases s
  · simp only [ite_true]
    change _=(EncodedGridEnumeration.dartEquiv (w+1) (h+1)
      ((RectangularGrid.enumeration (w+1) (h+1)).symm
        ((RibbonEdgeDeletion.enumeration _).symm (DrawingSelectedCoordinates.darts hd hf
          (rawEnumeration (extra G d) ((⟨i,0⟩ : Edges (extra G d)),0)))).val)).val
    rw [raw_selected]
    simp only [ite_true]
    rw [←segment_source]
    simp only [DrawingSubdivisionEdges.endpoints,DrawingSourceSubdivision.edgeEquiv,
      Equiv.sigmaCongrRight_apply]
    rw [List.getD_eq_getElem _ _ (by omega),List.getD_eq_getElem _ _ (by omega)]
    rfl
  · simp only [one_ne_zero,ite_false]
    change _=(EncodedGridEnumeration.dartEquiv (w+1) (h+1)
      ((RectangularGrid.enumeration (w+1) (h+1)).symm
        ((RibbonEdgeDeletion.enumeration _).symm (DrawingSelectedCoordinates.darts hd hf
          (rawEnumeration (extra G d) ((⟨i,Fin.last (extra G d i)⟩ : Edges (extra G d)),1)))).val)).val
    rw [raw_selected]
    simp only [one_ne_zero,ite_false]
    rw [←EncodedGridEnumeration.flip_code,←segment_source]
    congr 1
    simp only [DrawingSubdivisionEdges.endpoints,DrawingSourceSubdivision.edgeEquiv,
      extra]
    change EncodedDrawingEndpoints.segment (w+1) (h+1)
      ((DrawingUnitRoutes.route G d i.val).getD ((DrawingUnitRoutes.route G d i.val).length-2) (0,0))
      ((DrawingUnitRoutes.route G d i.val).getD ((DrawingUnitRoutes.route G d i.val).length-1) (0,0)) =
      EncodedDrawingEndpoints.segment (w+1) (h+1)
        (DrawingUnitRoutes.route G d i.val)[(DrawingUnitRoutes.route G d i.val).length-2]
        (DrawingUnitRoutes.route G d i.val)[(DrawingUnitRoutes.route G d i.val).length-2+1]
    have he : (DrawingUnitRoutes.route G d i.val).length-2+1=(DrawingUnitRoutes.route G d i.val).length-1 := by omega
    simp only [he]
    rw [List.getD_eq_getElem _ _ (by omega),List.getD_eq_getElem _ _ (by omega)]

#print axioms raw_selected
#print axioms segment_source
end SourceCountingReduction.DrawingEndpointCoordinates
