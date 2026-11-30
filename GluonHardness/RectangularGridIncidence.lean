import GluonHardness.RectangularGridFaces

namespace RectangularGrid

theorem rotate_val {n : Nat} (i : Fin n) :
    (finRotate n i).val=(i.val+1)%n := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n => simp [finRotate_apply,Fin.val_add,Nat.add_mod_mod]

def outerNext (w h : Nat) : Equiv.Perm (Outer w h) :=
  (outerIndex w h).trans ((finRotate _).trans (outerIndex w h).symm)

theorem outerNext_index (w h : Nat) (d : Outer w h) :
    outerIndex w h (outerNext w h d)=finRotate _ (outerIndex w h d) := by
  simp [outerNext]

@[simp] theorem index_top {w h : Nat} (x : Fin w) :
    (outerIndex w h (.inl (.inl x))).val=x.val := by simp [outerIndex]
@[simp] theorem index_right {w h : Nat} (y : Fin h) :
    (outerIndex w h (.inl (.inr y))).val=w+(h-1-y.val) := by simp [outerIndex,Fin.rev]; omega
@[simp] theorem index_bottom {w h : Nat} (x : Fin w) :
    (outerIndex w h (.inr (.inl x))).val=w+h+(w-1-x.val) := by simp [outerIndex,Fin.rev]; omega
@[simp] theorem index_left {w h : Nat} (y : Fin h) :
    (outerIndex w h (.inr (.inr y))).val=w+h+w+y.val := by simp [outerIndex]; omega

theorem outerNext_eq {w h : Nat} (d f : Outer w h)
    (he : ((outerIndex w h d).val+1)%((w+h)+(w+h))=(outerIndex w h f).val) :
    outerNext w h d=f := by
  apply (outerIndex w h).injective
  apply Fin.ext
  rw [outerNext_index,rotate_val]
  exact he

theorem top_step {w h : Nat} (x : Fin w) :
    outerNext (w+1) h (.inl (.inl x.castSucc))=.inl (.inl x.succ) := by
  apply outerNext_eq
  simp only [index_top,Fin.val_castSucc,Fin.val_succ]
  rw [Nat.mod_eq_of_lt (by omega)]

theorem right_step {w h : Nat} (y : Fin h) :
    outerNext w (h+1) (.inl (.inr y.succ))=.inl (.inr y.castSucc) := by
  apply outerNext_eq
  simp only [index_right,Fin.val_castSucc,Fin.val_succ]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem bottom_step {w h : Nat} (x : Fin w) :
    outerNext (w+1) h (.inr (.inl x.succ))=.inr (.inl x.castSucc) := by
  apply outerNext_eq
  simp only [index_bottom,Fin.val_castSucc,Fin.val_succ]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem left_step {w h : Nat} (y : Fin h) :
    outerNext w (h+1) (.inr (.inr y.castSucc))=.inr (.inr y.succ) := by
  apply outerNext_eq
  simp only [index_left,Fin.val_castSucc,Fin.val_succ]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem top_corner (w h : Nat) :
    outerNext (w+1) (h+1) (.inl (.inl (Fin.last w)))=.inl (.inr (Fin.last h)) := by
  apply outerNext_eq
  simp only [index_top,index_right,Fin.val_last]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem right_corner (w h : Nat) :
    outerNext (w+1) (h+1) (.inl (.inr 0))=.inr (.inl (Fin.last w)) := by
  apply outerNext_eq
  simp only [index_right,index_bottom,Fin.val_last,Fin.val_zero]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem bottom_corner (w h : Nat) :
    outerNext (w+1) (h+1) (.inr (.inl 0))=.inr (.inr 0) := by
  apply outerNext_eq
  simp only [index_bottom,index_left,Fin.val_zero]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem left_corner (w h : Nat) :
    outerNext (w+1) (h+1) (.inr (.inr (Fin.last h)))=.inl (.inl 0) := by
  apply outerNext_eq
  simp only [index_left,index_top,Fin.val_last,Fin.val_zero]
  have he : (w+1+(h+1)+(w+1)+h+1)=(w+1+(h+1))+(w+1+(h+1)) := by omega
  rw [he,Nat.mod_self]

/-- Every oriented face step starts at the endpoint of its previous dart. -/
theorem boundary_endpoint (w h : Nat) (d : Dart (w+1) (h+1)) :
    vertex (boundary (w+1) (h+1) d)=vertex (flip (w+1) (h+1) d) := by
  obtain ⟨d,rfl⟩ := (faceDartEquiv (w+1) (h+1)).symm.surjective d
  change vertex (boundary _ _ (assemble d))=vertex (flip _ _ (assemble d))
  rw [boundary_assemble]
  rcases d with ⟨⟨x,y⟩,s⟩ | ((x | y) | (x | y))
  · fin_cases s <;> simp [faceStep,assemble,vertex,flip,finRotate_apply]
  · change vertex (assemble (.inr (outerNext _ _ (.inl (.inl x)))))=_
    refine Fin.lastCases ?_ (fun x => ?_) x
    · rw [top_corner]; simp [assemble,vertex,flip]
    · rw [top_step]; simp [assemble,vertex,flip]
  · change vertex (assemble (.inr (outerNext _ _ (.inl (.inr y)))))=_
    refine Fin.cases ?_ (fun y => ?_) y
    · rw [right_corner]; simp [assemble,vertex,flip]
    · rw [right_step]; simp [assemble,vertex,flip]
  · change vertex (assemble (.inr (outerNext _ _ (.inr (.inl x)))))=_
    refine Fin.cases ?_ (fun x => ?_) x
    · rw [bottom_corner]; simp [assemble,vertex,flip]
    · rw [bottom_step]; simp [assemble,vertex,flip]
  · change vertex (assemble (.inr (outerNext _ _ (.inr (.inr y)))))=_
    refine Fin.lastCases ?_ (fun y => ?_) y
    · rw [left_corner]; simp [assemble,vertex,flip]
    · rw [left_step]; simp [assemble,vertex,flip]

theorem vertex_rotation (w h : Nat) (d : Dart (w+1) (h+1)) :
    vertex (rotation (w+1) (h+1) d)=vertex d := by
  obtain ⟨d,rfl⟩ := (boundary (w+1) (h+1)).surjective d
  simpa only [rotation,Equiv.trans_apply,Equiv.symm_apply_apply] using (boundary_endpoint w h d).symm

#print axioms boundary_endpoint
#print axioms vertex_rotation
end RectangularGrid
