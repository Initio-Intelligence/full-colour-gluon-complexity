import GluonHardness.RectangularGridEuler
import GluonHardness.SubdivisionGraphRibbon

/-! The literal finite grid as an EdgeList with its proved genus-zero ribbon. -/
noncomputable section
namespace RectangularGrid
open CoalitionRibbonSplice VariableSubdivision

def vertexIndex (w h : Nat) : Vertex w h ≃ Fin (Fintype.card (Vertex w h)) := Fintype.equivFin _

def graph (w h : Nat) : SubdivisionInterpolation.EdgeList
    (Fintype.card (Vertex w h)) (Fintype.card (Edge w h)) where
  left i := vertexIndex w h (vertex ((Fintype.equivFin (Edge w h)).symm i,0))
  right i := vertexIndex w h (vertex ((Fintype.equivFin (Edge w h)).symm i,1))

def label (w h : Nat) (d : Color.MedialNetwork.Dart (Fintype.card (Edge w h))) :
    Fin (Fintype.card (Vertex w h)) := vertexIndex w h (vertex ((enumeration w h).symm d))

theorem label_surjective (w h : Nat) : Function.Surjective (label (w+1) (h+1)) := by
  intro v
  obtain ⟨d,hd⟩ := vertex_surjective w h ((vertexIndex (w+1) (h+1)).symm v)
  refine ⟨enumeration (w+1) (h+1) d,?_⟩
  simp [label,hd]

theorem label_sameCycle (w h : Nat) (d f : Color.MedialNetwork.Dart (Fintype.card (Edge (w+1) (h+1)))) :
    (standardRotation (w+1) (h+1)).SameCycle d f ↔ label (w+1) (h+1) d=label (w+1) (h+1) f := by
  have ht := sameCycle_transport (enumeration (w+1) (h+1)) (rotation (w+1) (h+1))
    (standardRotation (w+1) (h+1)) (enumeration_rotation _ _)
    ((enumeration (w+1) (h+1)).symm d) ((enumeration (w+1) (h+1)).symm f)
  simp only [Equiv.apply_symm_apply] at ht
  rw [← ht,vertex_sameCycle_iff]
  exact (vertexIndex (w+1) (h+1)).injective.eq_iff.symm

def graphRibbon (w h : Nat) : GraphRibbon (graph (w+1) (h+1)) where
  rotation := standardRotation (w+1) (h+1)
  label := label (w+1) (h+1)
  surjective := label_surjective w h
  sameCycle := label_sameCycle w h
  left _ := rfl
  right _ := rfl
  euler := genus_zero w h

#print axioms graphRibbon
end RectangularGrid
