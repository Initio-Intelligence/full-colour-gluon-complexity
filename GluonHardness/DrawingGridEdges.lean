import GluonHardness.DrawingSubdivisionEdges
import GluonHardness.RectangularGridDarts

/-! Literal finite-grid darts for the unit segments of the supplied drawing.
The grid convention is the existing counterclockwise rectangular-grid ribbon. -/
namespace SourceCountingReduction.DrawingGridEdges
open Cslib.Complexity Cslib.Orthogonal

def gridPoint {w h : Nat} (a : RectangularGrid.Vertex w h) : Point :=
  (a.1.val, a.2.val)

theorem unit_steps {w h : Nat} (a b : RectangularGrid.Vertex w h)
    (hu : length (gridPoint a) (gridPoint b) = 1) :
    (b.1.val = a.1.val + 1 ∧ b.2.val = a.2.val) ∨
    (a.1.val = b.1.val + 1 ∧ b.2.val = a.2.val) ∨
    (b.1.val = a.1.val ∧ b.2.val = a.2.val + 1) ∨
    (b.1.val = a.1.val ∧ a.2.val = b.2.val + 1) := by
  simp only [length, gridPoint] at hu
  omega

/-- The oriented grid dart leaving `a` along the unit edge toward `b`. -/
def unitDart {w h : Nat} (a b : RectangularGrid.Vertex w h)
    (hu : length (gridPoint a) (gridPoint b) = 1) : RectangularGrid.Dart w h :=
  if hx : a.1.val < b.1.val then
    (.inl (⟨a.1.val, by have := b.1.isLt; omega⟩, a.2), 0)
  else if hx' : b.1.val < a.1.val then
    (.inl (⟨b.1.val, by have := a.1.isLt; omega⟩, a.2), 1)
  else if hy : a.2.val < b.2.val then
    (.inr (a.1, ⟨a.2.val, by have := b.2.isLt; omega⟩), 0)
  else
    (.inr (a.1, ⟨b.2.val, by
      have hs := unit_steps a b hu
      have := a.2.isLt
      rcases hs with hs | hs | hs | hs <;> omega⟩), 1)

theorem unitDart_vertex {w h : Nat} (a b : RectangularGrid.Vertex w h)
    (hu : length (gridPoint a) (gridPoint b) = 1) :
    RectangularGrid.vertex (unitDart a b hu) = a := by
  have hs := unit_steps a b hu
  unfold unitDart
  split_ifs <;> apply Prod.ext <;> apply Fin.ext <;>
    simp [RectangularGrid.vertex] <;>
    rcases hs with hs | hs | hs | hs <;> omega

theorem unitDart_opposite {w h : Nat} (a b : RectangularGrid.Vertex w h)
    (hu : length (gridPoint a) (gridPoint b) = 1) :
    RectangularGrid.vertex (RectangularGrid.flip w h (unitDart a b hu)) = b := by
  have hs := unit_steps a b hu
  unfold unitDart
  split_ifs <;> apply Prod.ext <;> apply Fin.ext <;>
    simp [RectangularGrid.vertex, RectangularGrid.flip] <;>
    rcases hs with hs | hs | hs | hs <;> omega

def gridVertex (w h : Nat) (p : Point)
    (hp : 0 ≤ p.1 ∧ p.1 ≤ w ∧ 0 ≤ p.2 ∧ p.2 ≤ h) : RectangularGrid.Vertex w h :=
  (⟨p.1.toNat, by omega⟩, ⟨p.2.toNat, by omega⟩)

theorem gridPoint_gridVertex (w h : Nat) (p : Point)
    (hp : 0 ≤ p.1 ∧ p.1 ≤ w ∧ 0 ≤ p.2 ∧ p.2 ≤ h) :
    gridPoint (gridVertex w h p hp) = p := by
  apply Prod.ext <;> simp only [gridPoint, gridVertex] <;> omega

#print axioms unitDart_vertex
#print axioms unitDart_opposite
#print axioms gridPoint_gridVertex
end SourceCountingReduction.DrawingGridEdges
