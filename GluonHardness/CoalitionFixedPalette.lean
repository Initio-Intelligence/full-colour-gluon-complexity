import Mathlib.Tactic.Ring
import GluonHardness.CoalitionVertexGadget

/-! Literal fixed-64-color attainment for the local wheel and edge pieces.
These are local witnesses, not a global graph or embedding construction. -/
namespace CoalitionLocalGadget

/-- Boundary corner colors lie in the first four colors. -/
def color64 (a : Fin 4) : Fin 64 := ⟨a.val,by omega⟩

def wheelColors (selected : Bool) : Fin 7 → Fin 4 :=
  if selected then ![0,0,1,0,1,0,1] else ![0,1,0,2,0,3,0]

def corner (i : Fin 3) : Fin 7 := ⟨2*i.val+1,by omega⟩
def nextCorner (i : Fin 3) : Fin 3 := ⟨(i.val+1)%3,Nat.mod_lt _ (by decide)⟩

theorem wheel_base (selected : Bool) : vertexBase (wheelColors selected)=3 := by
  cases selected <;> decide +kernel

theorem wheel_bonus (selected : Bool) :
    eqWeight (wheelColors selected 0) (wheelColors selected 1)=if selected then 1 else 0 := by
  cases selected <;> decide +kernel

theorem wheel_score (selected : Bool) (C : Int) :
    vertexScore (wheelColors selected) C=3*C+(if selected then 1 else 0) := by
  rw [vertexScore,wheel_base,wheel_bonus]
  ring

theorem wheel_boundary (selected : Bool) (i : Fin 3) :
    (wheelColors selected (corner i)=wheelColors selected (corner (nextCorner i))) ↔ selected=true := by
  cases selected <;> fin_cases i <;> decide +kernel

/-- Explicit alpha-extension choices, in the existing order x,x'. -/
def fill (a b c d : Fin 64) : Fin 64 × Fin 64 :=
  if a=b then (if c=d then (a,a) else (c,c)) else (b,a)

/-- The two fresh intermediate columns use colors4/5 and6/7. -/
def edgeColors (a b c d : Fin 4) : Fin 14 → Fin 64 :=
  let a' := color64 a
  let b' := color64 b
  let c' := color64 c
  let d' := color64 d
  let u : Fin 64 := 4
  let v : Fin 64 := if a=b then 5 else 4
  let w : Fin 64 := 6
  let z : Fin 64 := if c=d then 7 else 6
  let left := fill a' b' u v
  let middle := fill u v w z
  let right := fill w z c' d'
  ![a',b',u,v,w,z,c',d',left.1,left.2,middle.1,middle.2,right.1,right.2]

theorem edge_boundaries (a b c d : Fin 4) :
    edgeColors a b c d 0=color64 a ∧ edgeColors a b c d 1=color64 b ∧
    edgeColors a b c d 6=color64 c ∧ edgeColors a b c d 7=color64 d := by
  simp [edgeColors]

theorem edge_colors_score : ∀ a b c d : Fin 4,
    ¬(a=b ∧ c=d) → edgeScore (edgeColors a b c d)=16 := by
  decide +kernel

/-- Every two allowed wheel states have a literal matching edge coloring. -/
theorem wheel_edge_score (s t : Bool) (i j : Fin 3) (h : ¬(s=true ∧ t=true)) :
    edgeScore (edgeColors
      (wheelColors s (corner i)) (wheelColors s (corner (nextCorner i)))
      (wheelColors t (corner j)) (wheelColors t (corner (nextCorner j))))=16 := by
  apply edge_colors_score
  simpa only [wheel_boundary] using h

def wheelColors64 (selected : Bool) : Fin 7 → Fin 64 := color64 ∘ wheelColors selected

@[simp] theorem color64_eq (a b : Fin 4) : color64 a=color64 b ↔ a=b := by
  simp [color64,Fin.ext_iff]

theorem wheel64_score (selected : Bool) (C : Int) :
    vertexScore (wheelColors64 selected) C=3*C+(if selected then 1 else 0) := by
  have he : vertexScore (wheelColors64 selected) C=vertexScore (wheelColors selected) C := by
    simp only [vertexScore,vertexBase,eqWeight,wheelColors64,Function.comp_apply,color64_eq]
  rw [he,wheel_score]

theorem wheel_edge_boundaries (s t : Bool) (i j : Fin 3) :
    let c := edgeColors
      (wheelColors s (corner i)) (wheelColors s (corner (nextCorner i)))
      (wheelColors t (corner j)) (wheelColors t (corner (nextCorner j)))
    c 0=wheelColors64 s (corner i) ∧ c 1=wheelColors64 s (corner (nextCorner i)) ∧
    c 6=wheelColors64 t (corner j) ∧ c 7=wheelColors64 t (corner (nextCorner j)) := by
  exact edge_boundaries _ _ _ _

#print axioms wheel64_score
#print axioms wheel_edge_boundaries

#print axioms wheel_score
#print axioms wheel_boundary
#print axioms edge_colors_score
#print axioms wheel_edge_score
end CoalitionLocalGadget
