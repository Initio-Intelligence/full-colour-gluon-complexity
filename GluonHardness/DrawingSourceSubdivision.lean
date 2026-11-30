import GluonHardness.DrawingGridRoutes
import GluonHardness.SubdivisionSuppression

/-! Literal source edge-list and variable subdivision for a drawn graph.
Edges follow the normalized routes, from the second listed endpoint to the
first. All vertex labels and route-position edges remain explicit. -/
noncomputable section
namespace SourceCountingReduction.DrawingSourceSubdivision
open Cslib.Complexity Cslib.Orthogonal Cslib.Complexity.SAT.ExactOne DrawingUnitRoutes
open VariableSubdivision SubdivisionInterpolation

variable {G : Graph} {d : Graph.OrthogonalDrawing}

def sourceGraph (hd : Graph.IsPlanarOrthogonalDrawing G d) : EdgeList G.1.length G.2.length where
  left i := ⟨G.1.idxOf G.2[i.val].2,
    List.idxOf_lt_length_of_mem (hd.endpointsDeclared _ (List.getElem_mem i.isLt)).2⟩
  right i := ⟨G.1.idxOf G.2[i.val].1,
    List.idxOf_lt_length_of_mem (hd.endpointsDeclared _ (List.getElem_mem i.isLt)).1⟩

def extra (G : Graph) (d : Graph.OrthogonalDrawing) (i : Fin G.2.length) : Nat :=
  (route G d i.val).length-2

theorem route_length (hd : Graph.IsPlanarOrthogonalDrawing G d) (i : Fin G.2.length) :
    2 ≤ (route G d i.val).length := by
  have he := route_endpoints hd i.isLt
  have hn := sourceStart_ne_finish hd i.isLt
  generalize hr : route G d i.val=r at he ⊢
  rcases r with _ | ⟨a,_ | ⟨b,r⟩⟩
  · simp at he
  · simp only [List.head?_cons,List.getLast?_singleton,Option.some.injEq] at he
    exact False.elim (hn (he.1.symm.trans he.2))
  · simp

def internalEquiv (G : Graph) (d : Graph.OrthogonalDrawing) (i : Fin G.2.length) :
    Fin (extra G d i) ≃ DrawingSubdivisionVertices.Internal G d i where
  toFun j := ⟨⟨j.val+1,by have := j.isLt; dsimp [extra] at *; omega⟩,by simp,
    by have := j.isLt; dsimp [extra] at *; omega⟩
  invFun k := ⟨k.val.val-1,by have := k.property; dsimp [extra] at *; omega⟩
  left_inv j := by apply Fin.ext; simp
  right_inv k := by apply Subtype.ext; apply Fin.ext; have := k.property; dsimp; omega

def vertexEquiv (G : Graph) (d : Graph.OrthogonalDrawing) :
    Vertices G.1.length (extra G d) ≃ DrawingSubdivisionVertices.Vertex G d :=
  Equiv.sumCongr (Equiv.refl _) (Equiv.sigmaCongrRight (internalEquiv G d))

def point (G : Graph) (d : Graph.OrthogonalDrawing) (v : Vertices G.1.length (extra G d)) : Point :=
  DrawingSubdivisionVertices.point G d (vertexEquiv G d v)

theorem point_injective (hd : Graph.IsPlanarOrthogonalDrawing G d) :
    Function.Injective (point G d) :=
  (DrawingSubdivisionVertices.point_injective hd).comp (vertexEquiv G d).injective

theorem point_position (hd : Graph.IsPlanarOrthogonalDrawing G d) (i : Fin G.2.length)
    (k : Fin (extra G d i+2)) :
    point G d (position (sourceGraph hd) (extra G d) i k)=
      (route G d i.val)[k.val]'(by have := k.isLt; have := route_length hd i; dsimp [extra] at *; omega) := by
  have he := route_endpoints hd i.isLt
  have hlen := route_length hd i
  have hzero : 0 < (route G d i.val).length := by omega
  have hlast : (route G d i.val).length-1 < (route G d i.val).length := by omega
  rw [List.head?_eq_getElem?,List.getElem?_eq_getElem hzero,Option.some.injEq] at he
  rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem hlast,Option.some.injEq] at he
  refine Fin.cases ?_ (fun k=>?_) k
  · rw [position_zero]
    simpa [point,vertexEquiv,DrawingSubdivisionVertices.point,sourceGraph,
      sourceStart,List.getD_eq_getElem _ _ i.isLt] using he.1.symm
  · refine Fin.lastCases ?_ (fun k=>?_) k
    · rw [Fin.succ_last,position_last]
      have hidx : extra G d i+1=(route G d i.val).length-1 := by
        dsimp [extra]; omega
      simpa [point,vertexEquiv,DrawingSubdivisionVertices.point,sourceGraph,
        sourceFinish,List.getD_eq_getElem _ _ i.isLt,hidx] using he.2.symm
    · rw [position_internal]
      rfl

def edgeEquiv (hd : Graph.IsPlanarOrthogonalDrawing G d) :
    Edges (extra G d) ≃ DrawingSubdivisionEdges.Edge G d :=
  Equiv.sigmaCongrRight (fun i=>finCongr (by have := route_length hd i; dsimp [extra]; omega))

theorem edgeEquiv_left (hd : Graph.IsPlanarOrthogonalDrawing G d) (i : Edges (extra G d)) :
    point G d (left (sourceGraph hd) (extra G d) i)=
      (DrawingSubdivisionEdges.endpoints G d (edgeEquiv hd i)).1 := by
  exact point_position hd i.1 i.2.castSucc

theorem edgeEquiv_right (hd : Graph.IsPlanarOrthogonalDrawing G d) (i : Edges (extra G d)) :
    point G d (right (sourceGraph hd) (extra G d) i)=
      (DrawingSubdivisionEdges.endpoints G d (edgeEquiv hd i)).2 := by
  exact point_position hd i.1 i.2.succ

#print axioms sourceGraph
#print axioms point_injective
#print axioms point_position
#print axioms edgeEquiv_left
#print axioms edgeEquiv_right
end SourceCountingReduction.DrawingSourceSubdivision
