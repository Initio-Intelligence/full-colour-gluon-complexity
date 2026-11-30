import GluonHardness.SubdivisionExactQuotients
import Mathlib.GroupTheory.Perm.Fin

/-! Literal rectangular-grid edges and their cell/outer-face dart decomposition. -/
namespace RectangularGrid

abbrev Edge (w h : Nat) := (Fin w × Fin (h+1)) ⊕ (Fin (w+1) × Fin h)
abbrev Dart (w h : Nat) := Edge w h × Fin 2
abbrev Vertex (w h : Nat) := Fin (w+1) × Fin (h+1)
abbrev Cell (w h : Nat) := Fin w × Fin h
abbrev Outer (w h : Nat) := (Fin w ⊕ Fin h) ⊕ (Fin w ⊕ Fin h)
abbrev FaceDart (w h : Nat) := (Cell w h × Fin 4) ⊕ Outer w h

def vertex {w h : Nat} : Dart w h → Vertex w h
  | (.inl (x,y),s) => (if s=0 then x.castSucc else x.succ,y)
  | (.inr (x,y),s) => (x,if s=0 then y.castSucc else y.succ)

def flip (w h : Nat) : Equiv.Perm (Dart w h) :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.swap 0 1)

def classify {w h : Nat} : Dart w h → FaceDart w h
  | (.inl (x,y),s) => if s=0 then
      Fin.lastCases (.inr (.inl (.inl x))) (fun j => .inl ((x,j),0)) y
    else Fin.cases (.inr (.inr (.inl x))) (fun j => .inl ((x,j),2)) y
  | (.inr (x,y),s) => if s=0 then
      Fin.cases (.inr (.inr (.inr y))) (fun i => .inl ((i,y),1)) x
    else Fin.lastCases (.inr (.inl (.inr y))) (fun i => .inl ((i,y),3)) x

def assemble {w h : Nat} : FaceDart w h → Dart w h
  | .inl ((x,y),s) => ![(.inl (x,y.castSucc),0),(.inr (x.succ,y),0),
      (.inl (x,y.succ),1),(.inr (x.castSucc,y),1)] s
  | .inr (.inl (.inl x)) => (.inl (x,Fin.last h),0)
  | .inr (.inl (.inr y)) => (.inr (Fin.last w,y),1)
  | .inr (.inr (.inl x)) => (.inl (x,0),1)
  | .inr (.inr (.inr y)) => (.inr (0,y),0)

def faceDartEquiv (w h : Nat) : Dart w h ≃ FaceDart w h where
  toFun := classify
  invFun := assemble
  left_inv d := by
    rcases d with ⟨⟨x,y⟩ | ⟨x,y⟩,s⟩ <;> fin_cases s
    · refine Fin.lastCases ?_ (fun j => ?_) y <;> simp [classify,assemble]
    · refine Fin.cases ?_ (fun j => ?_) y <;> simp [classify,assemble]
    · refine Fin.cases ?_ (fun i => ?_) x <;> simp [classify,assemble]
    · refine Fin.lastCases ?_ (fun i => ?_) x <;> simp [classify,assemble]
  right_inv d := by
    rcases d with ⟨⟨x,y⟩,s⟩ | ((x | y) | (x | y))
    · fin_cases s <;> simp [classify,assemble]
    all_goals simp [classify,assemble]

/-- Top runs east, right runs south, bottom runs west, left runs north. -/
def outerIndex (w h : Nat) : Outer w h ≃ Fin ((w+h)+(w+h)) :=
  (Equiv.sumCongr
    (Equiv.sumCongr (Equiv.refl _) (Fin.revPerm))
    (Equiv.sumCongr (Fin.revPerm) (Equiv.refl _))).trans
  ((Equiv.sumCongr finSumFinEquiv finSumFinEquiv).trans finSumFinEquiv)

def faceStep (w h : Nat) : Equiv.Perm (FaceDart w h) :=
  Equiv.sumCongr (Equiv.prodCongr (Equiv.refl _) (finRotate 4))
    ((outerIndex w h).trans ((finRotate _).trans (outerIndex w h).symm))

def boundary (w h : Nat) : Equiv.Perm (Dart w h) :=
  (faceDartEquiv w h).trans ((faceStep w h).trans (faceDartEquiv w h).symm)

/-- The vertex rotation is determined by the literal edge flip and oriented
cell/outer boundary walks. Its incidence law is proved separately. -/
def rotation (w h : Nat) : Equiv.Perm (Dart w h) :=
  (boundary w h).symm.trans (flip w h)

@[simp] theorem boundary_assemble (w h : Nat) (d : FaceDart w h) :
    boundary w h (assemble d)=assemble (faceStep w h d) := by
  exact congrArg (faceDartEquiv w h).symm (congrArg (faceStep w h) ((faceDartEquiv w h).apply_symm_apply d))

#print axioms faceDartEquiv
#print axioms outerIndex
end RectangularGrid
