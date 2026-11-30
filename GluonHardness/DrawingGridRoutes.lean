import GluonHardness.DrawingGridEdges
import GluonHardness.RectangularGridGraph
import GluonHardness.RibbonSubgraph

/-! Select the literal finite-grid edges used by the actual drawing routes.
Route/position indices are not collapsed by the selection. The resulting
selected graph has a proved genus-zero ribbon from the full rectangular grid;
identifying its rotation with the source subdivision remains a further step. -/
noncomputable section
namespace SourceCountingReduction.DrawingGridRoutes
open Cslib.Complexity Cslib.Orthogonal DrawingUnitRoutes DrawingGridEdges
open DrawingSubdivisionEdges

variable {G : Graph} {d : Graph.OrthogonalDrawing} {w h : Nat}

theorem endpoints_bounds (hd : Graph.IsPlanarOrthogonalDrawing G d)
    (hf : Graph.drawingFits d w h) (e : Edge G d) :
    (0 ≤ (endpoints G d e).1.1 ∧ (endpoints G d e).1.1 ≤ w ∧
      0 ≤ (endpoints G d e).1.2 ∧ (endpoints G d e).1.2 ≤ h) ∧
    (0 ≤ (endpoints G d e).2.1 ∧ (endpoints G d e).2.1 ≤ w ∧
      0 ≤ (endpoints G d e).2.2 ∧ (endpoints G d e).2.2 ≤ h) := by
  have hm := List.of_mem_zip (endpoints_mem G d e)
  exact ⟨route_bounds hd hf e.1.isLt hm.1,
    route_bounds hd hf e.1.isLt (List.mem_of_mem_tail hm.2)⟩

def sourceDart (hd : Graph.IsPlanarOrthogonalDrawing G d)
    (hf : Graph.drawingFits d w h) (e : Edge G d) : RectangularGrid.Dart w h :=
  unitDart (gridVertex w h (endpoints G d e).1 (endpoints_bounds hd hf e).1)
    (gridVertex w h (endpoints G d e).2 (endpoints_bounds hd hf e).2) (by
      rw [gridPoint_gridVertex, gridPoint_gridVertex]
      exact endpoints_unit hd e)

theorem sourceDart_left (hd : Graph.IsPlanarOrthogonalDrawing G d)
    (hf : Graph.drawingFits d w h) (e : Edge G d) :
    gridPoint (RectangularGrid.vertex (sourceDart hd hf e)) = (endpoints G d e).1 := by
  rw [sourceDart, unitDart_vertex, gridPoint_gridVertex]

theorem sourceDart_right (hd : Graph.IsPlanarOrthogonalDrawing G d)
    (hf : Graph.drawingFits d w h) (e : Edge G d) :
    gridPoint (RectangularGrid.vertex (RectangularGrid.flip w h (sourceDart hd hf e))) =
      (endpoints G d e).2 := by
  rw [sourceDart, unitDart_opposite, gridPoint_gridVertex]

theorem dart_endpoints (a b : RectangularGrid.Dart w h) (hab : a.1 = b.1) :
    (gridPoint (RectangularGrid.vertex a), gridPoint (RectangularGrid.vertex (RectangularGrid.flip w h a))) =
      (gridPoint (RectangularGrid.vertex b), gridPoint (RectangularGrid.vertex (RectangularGrid.flip w h b))) ∨
    (gridPoint (RectangularGrid.vertex a), gridPoint (RectangularGrid.vertex (RectangularGrid.flip w h a))) =
      (gridPoint (RectangularGrid.vertex (RectangularGrid.flip w h b)), gridPoint (RectangularGrid.vertex b)) := by
  rcases a with ⟨i, s⟩
  rcases b with ⟨j, t⟩
  change i = j at hab
  subst j
  fin_cases s <;> fin_cases t <;> cases i <;>
    simp [RectangularGrid.vertex, RectangularGrid.flip]

theorem sourceEdge_injective (hd : Graph.IsPlanarOrthogonalDrawing G d)
    (hf : Graph.drawingFits d w h) : Function.Injective (fun e => (sourceDart hd hf e).1) := by
  intro e f he
  apply endpoints_unique hd e f
  have hp := dart_endpoints (sourceDart hd hf e) (sourceDart hd hf f) he
  simpa only [sourceDart_left, sourceDart_right, Prod.eta] using hp

def sourceIndex (hd : Graph.IsPlanarOrthogonalDrawing G d)
    (hf : Graph.drawingFits d w h) (e : Edge G d) : Fin (Fintype.card (RectangularGrid.Edge w h)) :=
  Fintype.equivFin (RectangularGrid.Edge w h) (sourceDart hd hf e).1

theorem sourceIndex_injective (hd : Graph.IsPlanarOrthogonalDrawing G d)
    (hf : Graph.drawingFits d w h) : Function.Injective (sourceIndex hd hf) :=
  (Fintype.equivFin _).injective.comp (sourceEdge_injective hd hf)

def selectedEdges (hd : Graph.IsPlanarOrthogonalDrawing G d)
    (hf : Graph.drawingFits d w h) : Finset (Fin (Fintype.card (RectangularGrid.Edge w h))) :=
  Finset.univ.image (sourceIndex hd hf)

def edgeEquiv (hd : Graph.IsPlanarOrthogonalDrawing G d)
    (hf : Graph.drawingFits d w h) : Edge G d ≃ selectedEdges hd hf :=
  Equiv.ofBijective (fun e => ⟨sourceIndex hd hf e, Finset.mem_image.mpr ⟨e, Finset.mem_univ _, rfl⟩⟩)
    ⟨fun _ _ he => sourceIndex_injective hd hf (congrArg Subtype.val he), by
      rintro ⟨e, he⟩
      obtain ⟨a, _, ha⟩ := Finset.mem_image.mp he
      exact ⟨a, Subtype.ext ha⟩⟩

/-- A checked ribbon for the selected, actual finite-grid graph. Its vertex
set consists of used grid vertices; isolated source vertices are not included. -/
def selectedRibbon (hd : Graph.IsPlanarOrthogonalDrawing G d)
    (hf : Graph.drawingFits d (w + 1) (h + 1)) :=
  RibbonEdgeDeletion.graphRibbon (RectangularGrid.graphRibbon w h) (selectedEdges hd hf)

#print axioms sourceEdge_injective
#print axioms edgeEquiv
#print axioms selectedRibbon
end SourceCountingReduction.DrawingGridRoutes
