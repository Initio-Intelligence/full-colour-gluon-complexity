import GluonHardness.EncodedGridFaces

/-! Correctness of the actual numeric grid table, including both list inversions.
No finite-choice enumeration is used by the executed compiler. -/
noncomputable section
namespace SourceCountingReduction.EncodedGridEnumeration
open RectangularGrid

def coordinateEquiv (w h : Nat) : Fin (EncodedGridRotation.faceCount w h) ≃
    Fin (EncodedGridRotation.edgeCount w h*2) :=
  (faceEquiv w h).symm.trans ((faceDartEquiv w h).symm.trans (dartEquiv w h))

theorem coordinates_length (w h : Nat) :
    (EncodedGridRotation.coordinates w h).length=EncodedGridRotation.faceCount w h := by
  simp [EncodedGridRotation.coordinates]

theorem coordinates_get (w h : Nat) (i : Fin (EncodedGridRotation.faceCount w h)) :
    (EncodedGridRotation.coordinates w h).getD i.val 0=(coordinateEquiv w h i).val := by
  rw [List.getD_eq_getElem _ _ (by rw [coordinates_length]; exact i.isLt)]
  simp only [EncodedGridRotation.coordinates,List.getElem_map,List.getElem_range]
  have hh := assemble_code ((faceEquiv w h).symm i)
  change EncodedGridRotation.assemble w h i.val =
    (dartEquiv w h (RectangularGrid.assemble ((faceEquiv w h).symm i))).val
  simpa only [Equiv.apply_symm_apply] using hh

theorem coordinates_nodup (w h : Nat) : (EncodedGridRotation.coordinates w h).Nodup := by
  apply List.nodup_iff_injective_get.mpr
  intro i j he
  let i' : Fin (EncodedGridRotation.faceCount w h) := i.cast (coordinates_length w h)
  let j' : Fin (EncodedGridRotation.faceCount w h) := j.cast (coordinates_length w h)
  have hi := coordinates_get w h i'
  have hj := coordinates_get w h j'
  change List.getD _ i.val 0 = _ at hi
  rw [List.getD_eq_getElem _ _ i.isLt] at hi
  change List.getD _ j.val 0 = _ at hj
  rw [List.getD_eq_getElem _ _ j.isLt] at hj
  have hh := (coordinateEquiv w h).injective (Fin.ext (hi.symm.trans (he.trans hj)))
  apply Fin.ext
  exact congrArg (fun z : Fin (EncodedGridRotation.faceCount w h) => z.val) hh

theorem coordinates_index (w h : Nat) (f : FaceDart w h) :
    (EncodedGridRotation.coordinates w h).idxOf (dartEquiv w h (RectangularGrid.assemble f)).val=
      (faceEquiv w h f).val := by
  have hh := coordinates_get w h (faceEquiv w h f)
  change (EncodedGridRotation.coordinates w h).getD (faceEquiv w h f).val 0=
    (dartEquiv w h (RectangularGrid.assemble ((faceEquiv w h).symm (faceEquiv w h f)))).val at hh
  rw [Equiv.symm_apply_apply] at hh
  have hi : (faceEquiv w h f).val<(EncodedGridRotation.coordinates w h).length := by
    rw [coordinates_length]; exact (faceEquiv w h f).isLt
  rw [List.getD_eq_getElem _ _ hi] at hh
  rw [←hh]
  exact (coordinates_nodup w h).idxOf_getElem _ hi

theorem boundary_length (w h : Nat) :
    (EncodedGridRotation.boundary w h).length=EncodedGridRotation.edgeCount w h*2 := by
  simp [EncodedGridRotation.boundary]

theorem boundary_get (w h : Nat) (d : Dart w h) :
    (EncodedGridRotation.boundary w h).getD (dartEquiv w h d).val 0=
      (dartEquiv w h (RectangularGrid.boundary w h d)).val := by
  obtain ⟨f,rfl⟩ := (faceDartEquiv w h).symm.surjective d
  change (EncodedGridRotation.boundary w h).getD (dartEquiv w h (RectangularGrid.assemble f)).val 0=_
  rw [List.getD_eq_getElem _ _ (by rw [boundary_length]; exact (dartEquiv w h _).isLt)]
  simp only [EncodedGridRotation.boundary,List.getElem_map,List.getElem_range]
  rw [coordinates_index,next_code,coordinates_get]
  change (dartEquiv w h (RectangularGrid.assemble ((faceEquiv w h).symm (faceEquiv w h (faceStep w h f))))).val=_
  rw [Equiv.symm_apply_apply]
  exact congrArg (fun d => (dartEquiv w h d).val) (boundary_assemble w h f).symm

def boundaryPermutation (w h : Nat) : Equiv.Perm (Fin (EncodedGridRotation.edgeCount w h*2)) :=
  ((dartEquiv w h).symm.trans (RectangularGrid.boundary w h)).trans (dartEquiv w h)

theorem boundary_get_index (w h : Nat) (i : Fin (EncodedGridRotation.edgeCount w h*2)) :
    (EncodedGridRotation.boundary w h).getD i.val 0=(boundaryPermutation w h i).val := by
  simpa only [boundaryPermutation, Equiv.trans_apply, Equiv.apply_symm_apply] using boundary_get w h ((dartEquiv w h).symm i)

theorem boundary_nodup (w h : Nat) : (EncodedGridRotation.boundary w h).Nodup := by
  apply List.nodup_iff_injective_get.mpr
  intro i j he
  let i' := i.cast (boundary_length w h)
  let j' := j.cast (boundary_length w h)
  have hi := boundary_get_index w h i'
  have hj := boundary_get_index w h j'
  change List.getD _ i.val 0 = _ at hi
  rw [List.getD_eq_getElem _ _ i.isLt] at hi
  change List.getD _ j.val 0 = _ at hj
  rw [List.getD_eq_getElem _ _ j.isLt] at hj
  have hh := (boundaryPermutation w h).injective (Fin.ext (hi.symm.trans (he.trans hj)))
  apply Fin.ext
  exact congrArg (fun z : Fin (EncodedGridRotation.edgeCount w h*2) => z.val) hh

theorem boundary_index (w h : Nat) (d : Dart w h) :
    (EncodedGridRotation.boundary w h).idxOf (dartEquiv w h d).val=
      (dartEquiv w h ((RectangularGrid.boundary w h).symm d)).val := by
  have hh := boundary_get w h ((RectangularGrid.boundary w h).symm d)
  rw [Equiv.apply_symm_apply] at hh
  have hi : (dartEquiv w h ((RectangularGrid.boundary w h).symm d)).val<
      (EncodedGridRotation.boundary w h).length := by rw [boundary_length]; exact (dartEquiv w h _).isLt
  rw [List.getD_eq_getElem _ _ hi] at hh
  rw [←hh]
  exact (boundary_nodup w h).idxOf_getElem _ hi

theorem compile_length (w h : Nat) :
    (EncodedGridRotation.compile w h).length=EncodedGridRotation.edgeCount w h*2 := by
  simp [EncodedGridRotation.compile]

theorem compile_get (w h : Nat) (d : Dart w h) :
    (EncodedGridRotation.compile w h).getD (dartEquiv w h d).val 0=
      (dartEquiv w h (rotation w h d)).val := by
  rw [List.getD_eq_getElem _ _ (by rw [compile_length]; exact (dartEquiv w h d).isLt)]
  simp only [EncodedGridRotation.compile,List.getElem_map,List.getElem_range]
  rw [boundary_index,flip_code]
  rfl

def rotationPermutation (w h : Nat) : Equiv.Perm (Fin (EncodedGridRotation.edgeCount w h*2)) :=
  ((dartEquiv w h).symm.trans (rotation w h)).trans (dartEquiv w h)

theorem compile_lookup (w h : Nat) (i : Fin (EncodedGridRotation.edgeCount w h*2)) :
    (EncodedGridRotation.compile w h).getD i.val 0=(rotationPermutation w h i).val := by
  simpa only [rotationPermutation, Equiv.trans_apply, Equiv.apply_symm_apply] using compile_get w h ((dartEquiv w h).symm i)

#print axioms compile_get
#print axioms compile_lookup
end SourceCountingReduction.EncodedGridEnumeration
