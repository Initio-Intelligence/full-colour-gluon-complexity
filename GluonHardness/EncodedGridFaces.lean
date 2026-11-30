import GluonHardness.EncodedGridEnumeration

/-! The literal executable face-walk encoding agrees with every cell dart and
each side of the outer boundary, including the corners. -/
namespace SourceCountingReduction.EncodedGridEnumeration
open RectangularGrid

theorem cell_code_lt {w h : Nat} (x : Fin w) (y : Fin h) (s : Fin 4) :
    (x.val*h+y.val)*4+s.val<w*h*4 := by
  have hb := Nat.mul_le_mul_right h (Nat.succ_le_of_lt x.isLt)
  simp only [Nat.succ_mul] at hb
  have := y.isLt
  have := s.isLt
  omega

theorem cell_div {w h : Nat} (x : Fin w) (y : Fin h) : (x.val*h+y.val)/h=x.val := by
  have hp : 0<h := Nat.zero_lt_of_lt y.isLt
  rw [Nat.add_comm,Nat.add_mul_div_right _ _ hp,Nat.div_eq_of_lt y.isLt]
  omega

theorem cell_mod {w h : Nat} (x : Fin w) (y : Fin h) : (x.val*h+y.val)%h=y.val := by
  simp [Nat.add_mod,Nat.mod_eq_of_lt y.isLt]

theorem assemble_inner {w h : Nat} (x : Fin w) (y : Fin h) (s : Fin 4) :
    EncodedGridRotation.assemble w h (faceEquiv w h (.inl ((x,y),s))).val=
      (dartEquiv w h (RectangularGrid.assemble (.inl ((x,y),s)))).val := by
  rw [face_inner,EncodedGridRotation.assemble,ite_eq_left (cell_code_lt x y s)]
  have hdiv : ((x.val*h+y.val)*4+s.val)/4=x.val*h+y.val := by omega
  have hmod : ((x.val*h+y.val)*4+s.val)%4=s.val := by omega
  simp only [hdiv,hmod,cell_div,cell_mod]
  fin_cases s <;> simp [RectangularGrid.assemble,dart_horizontal,dart_vertical]

theorem assemble_outer {w h : Nat} (o : Outer w h) :
    EncodedGridRotation.assemble w h (faceEquiv w h (.inr o)).val=
      (dartEquiv w h (RectangularGrid.assemble (.inr o))).val := by
  rw [face_outer,EncodedGridRotation.assemble,ite_eq_right (by omega)]
  simp only [Nat.add_sub_cancel_left]
  rcases o with ((x|y)|(x|y))
  · simp [index_top,x.isLt,RectangularGrid.assemble,dart_horizontal]
  · rw [index_right]
    have hy := y.isLt
    simp only [show ¬w+(h-1-y.val)<w by omega,ite_false,
      show w+(h-1-y.val)<w+h by omega,ite_true]
    have he : h-1-(h-1-y.val)=y.val := by omega
    simp [he,RectangularGrid.assemble,dart_vertical]
  · rw [index_bottom]
    have hx := x.isLt
    simp only [show ¬w+h+(w-1-x.val)<w by omega,ite_false,
      show ¬w+h+(w-1-x.val)<w+h by omega,ite_false,
      show w+h+(w-1-x.val)<w+h+w by omega,ite_true]
    have he : w-1-(w-1-x.val)=x.val := by omega
    simp [he,RectangularGrid.assemble,dart_horizontal]
  · rw [index_left]
    simp only [show ¬w+h+w+y.val<w by omega,ite_false,
      show ¬w+h+w+y.val<w+h by omega,ite_false,
      show ¬w+h+w+y.val<w+h+w by omega,ite_false,Nat.add_sub_cancel_left]
    simp [RectangularGrid.assemble,dart_vertical]

theorem assemble_code {w h : Nat} (f : FaceDart w h) :
    EncodedGridRotation.assemble w h (faceEquiv w h f).val=
      (dartEquiv w h (RectangularGrid.assemble f)).val := by
  rcases f with ⟨⟨x,y⟩,s⟩|o
  · exact assemble_inner x y s
  · exact assemble_outer o

theorem next_code {w h : Nat} (f : FaceDart w h) :
    EncodedGridRotation.faceNext w h (faceEquiv w h f).val=
      (faceEquiv w h (faceStep w h f)).val := by
  rcases f with ⟨⟨x,y⟩,s⟩|o
  · change EncodedGridRotation.faceNext w h (faceEquiv w h (.inl ((x,y),s))).val=
      (faceEquiv w h (.inl ((x,y),finRotate 4 s))).val
    rw [face_inner,face_inner,EncodedGridRotation.faceNext,ite_eq_left (cell_code_lt x y s),rotate_val]
    omega
  · change EncodedGridRotation.faceNext w h (faceEquiv w h (.inr o)).val=
      (faceEquiv w h (.inr (outerNext w h o))).val
    rw [face_outer,face_outer,EncodedGridRotation.faceNext,ite_eq_right (by omega),outerNext_index,rotate_val]
    simp

#print axioms assemble_code
#print axioms next_code
end SourceCountingReduction.EncodedGridEnumeration
