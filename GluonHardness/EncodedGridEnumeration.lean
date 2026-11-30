import GluonHardness.EncodedGridRotation
import GluonHardness.RectangularGridGraph

/-! Explicit arithmetic grid numbering, independent of Fintype.equivFin. -/
namespace SourceCountingReduction.EncodedGridEnumeration
open RectangularGrid

def edgeEquiv (w h : Nat) : Edge w h ≃ Fin (EncodedGridRotation.edgeCount w h) :=
  (Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv

def dartEquiv (w h : Nat) : Dart w h ≃ Fin (EncodedGridRotation.edgeCount w h*2) :=
  (Equiv.prodCongr (edgeEquiv w h) (Equiv.refl _)).trans finProdFinEquiv

def faceEquiv (w h : Nat) : FaceDart w h ≃ Fin (EncodedGridRotation.faceCount w h) :=
  (Equiv.sumCongr ((Equiv.prodCongr finProdFinEquiv (Equiv.refl _)).trans finProdFinEquiv)
    (outerIndex w h)).trans finSumFinEquiv

theorem dart_horizontal {w h : Nat} (x : Fin w) (y : Fin (h+1)) (s : Fin 2) :
    (dartEquiv w h (.inl (x,y),s)).val=EncodedGridRotation.horizontal h x.val y.val s.val := by
  change s.val+2*(y.val+(h+1)*x.val)=2*(x.val*(h+1)+y.val)+s.val
  ring

theorem dart_vertical {w h : Nat} (x : Fin (w+1)) (y : Fin h) (s : Fin 2) :
    (dartEquiv w h (.inr (x,y),s)).val=EncodedGridRotation.vertical w h x.val y.val s.val := by
  change s.val+2*(w*(h+1)+(y.val+h*x.val))=2*(w*(h+1)+x.val*h+y.val)+s.val
  ring

theorem face_inner {w h : Nat} (x : Fin w) (y : Fin h) (s : Fin 4) :
    (faceEquiv w h (.inl ((x,y),s))).val=(x.val*h+y.val)*4+s.val := by
  change s.val+4*(y.val+h*x.val)=(x.val*h+y.val)*4+s.val
  ring

theorem face_outer {w h : Nat} (o : Outer w h) :
    (faceEquiv w h (.inr o)).val=w*h*4+(outerIndex w h o).val := by
  rfl

theorem flip_code {w h : Nat} (d : Dart w h) :
    EncodedGridRotation.flip (dartEquiv w h d).val=(dartEquiv w h (RectangularGrid.flip w h d)).val := by
  rcases d with ⟨e,s⟩
  fin_cases s <;> simp [dartEquiv,RectangularGrid.flip,finProdFinEquiv,EncodedGridRotation.flip]
  all_goals omega

#print axioms dartEquiv
#print axioms faceEquiv
end SourceCountingReduction.EncodedGridEnumeration
