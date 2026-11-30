import GluonHardness.RectangularGridIncidence

noncomputable section
namespace RectangularGrid
open CoalitionRibbonSplice

abbrev Components (w h : Nat) := PairComponents (rotation w h) (flip w h)
def componentMk (w h : Nat) (d : Dart w h) : Components w h := pairMk _ _ d

theorem component_boundary (w h : Nat) (d : Dart w h) :
    componentMk w h (boundary w h d)=componentMk w h d := by
  have he := pair_rotation (rotation w h) (flip w h) (boundary w h d)
  simp only [rotation,Equiv.trans_apply,Equiv.symm_apply_apply] at he
  exact he.trans (pair_edge _ _ d).symm

theorem component_faceStep (w h : Nat) (d : FaceDart w h) :
    componentMk w h (assemble (faceStep w h d))=componentMk w h (assemble d) := by
  rw [← boundary_assemble]
  exact component_boundary w h _

theorem inner_component (w h : Nat) (c : Cell w h) (s : Fin 4) :
    componentMk w h (assemble (.inl (c,s)))=componentMk w h (assemble (.inl (c,0))) := by
  apply constant_of_rotate (by decide : 0<4) (fun j => componentMk w h (assemble (.inl (c,j))))
  intro j
  exact component_faceStep w h (.inl (c,j))

theorem outer_component (w h : Nat) (hwh : 0<w+h) (d f : Outer w h) :
    componentMk w h (assemble (.inr d))=componentMk w h (assemble (.inr f)) := by
  have hh (j : Fin ((w+h)+(w+h))) :
      componentMk w h (assemble (.inr ((outerIndex w h).symm (finRotate _ j))))=
      componentMk w h (assemble (.inr ((outerIndex w h).symm j))) := by
    have he := component_faceStep w h (.inr ((outerIndex w h).symm j))
    simpa only [faceStep,Equiv.sumCongr_apply,Equiv.trans_apply,Equiv.apply_symm_apply,Sum.map_inr] using he
  simpa using constant_of_rotate (by omega : 0<(w+h)+(w+h))
    (fun j => componentMk w h (assemble (.inr ((outerIndex w h).symm j)))) hh
    ((outerIndex w h) d) ((outerIndex w h) f)

def baseDart (w h : Nat) : Dart (w+1) (h+1) := (.inl (0,0),1)

theorem cell_component (w h : Nat) (x : Fin (w+1)) (y : Fin (h+1)) :
    componentMk (w+1) (h+1) (assemble (.inl ((x,y),0)))=
      componentMk (w+1) (h+1) (baseDart w h) := by
  refine Fin.induction ?_ (fun j ih => ?_) y
  · have he := pair_edge (rotation (w+1) (h+1)) (flip _ _) (.inl (x,0),0)
    have ho := outer_component (w+1) (h+1) (by omega) (.inr (.inl x)) (.inr (.inl 0))
    exact he.trans ho
  · have he := pair_edge (rotation (w+1) (h+1)) (flip _ _) (.inl (x,j.succ.castSucc),0)
    have hi := inner_component (w+1) (h+1) (x,j.castSucc) 2
    exact he.trans (hi.trans ih)

theorem component_all (w h : Nat) (d : Dart (w+1) (h+1)) :
    componentMk (w+1) (h+1) d=componentMk (w+1) (h+1) (baseDart w h) := by
  obtain ⟨d,rfl⟩ := (faceDartEquiv (w+1) (h+1)).symm.surjective d
  rcases d with ⟨⟨x,y⟩,s⟩ | d
  · exact (inner_component _ _ (x,y) s).trans (cell_component w h x y)
  · exact outer_component _ _ (by omega) d (.inr (.inl 0))

theorem component_count (w h : Nat) : Fintype.card (Components (w+1) (h+1))=1 := by
  letI : Unique (Components (w+1) (h+1)) := {
    default := componentMk _ _ (baseDart w h)
    uniq := by
      intro q
      induction q using Quot.ind with
      | mk d => exact component_all w h d }
  exact Fintype.card_unique

#print axioms component_all
#print axioms component_count
end RectangularGrid
