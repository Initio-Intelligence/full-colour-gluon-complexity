import GluonHardness.CNFOrderedRuntime

/-! Literal rectangular-grid rotation tables. Edges use horizontal-then-vertical
row-major numbering and darts use twice the edge index plus the endpoint side.
The oriented cell/outer walks define the boundary permutation; list inversion
and the edge flip recover the vertex rotation. All functions are total. -/
namespace SourceCountingReduction.EncodedGridRotation
open Turing.MultiTapeTM

def edgeCount (w h : Nat) : Nat := w*(h+1)+(w+1)*h
def faceCount (w h : Nat) : Nat := w*h*4+((w+h)+(w+h))
def horizontal (h x y s : Nat) : Nat := 2*(x*(h+1)+y)+s
def vertical (w h x y s : Nat) : Nat := 2*(w*(h+1)+x*h+y)+s

def assemble (w h k : Nat) : Nat :=
  if k<w*h*4 then
    let x := k/4/h
    let y := k/4%h
    let s := k%4
    if s=0 then horizontal h x y 0
    else if s=1 then vertical w h (x+1) y 0
    else if s=2 then horizontal h x (y+1) 1
    else vertical w h x y 1
  else
    let t := k-w*h*4
    if t<w then horizontal h t h 0
    else if t<w+h then vertical w h w (h-1-(t-w)) 1
    else if t<w+h+w then horizontal h (w-1-(t-(w+h))) 0 1
    else vertical w h 0 (t-(w+h+w)) 0

def faceNext (w h k : Nat) : Nat :=
  if k<w*h*4 then k/4*4+(k+1)%4
  else w*h*4+(k-w*h*4+1)%((w+h)+(w+h))

def coordinates (w h : Nat) : List Nat := (List.range (faceCount w h)).map (assemble w h)
def boundary (w h : Nat) : List Nat :=
  (List.range (edgeCount w h*2)).map (fun i=>
    (coordinates w h).getD (faceNext w h ((coordinates w h).idxOf i)) 0)
def flip (i : Nat) : Nat := i/2*2+(1-i%2)
def compile (w h : Nat) : List Nat :=
  (List.range (edgeCount w h*2)).map (fun i=>flip ((boundary w h).idxOf i))

abbrev sizeEncoding := encPair encUnary encUnary
abbrev indexEncoding := encPair sizeEncoding encUnary

@[fun_prop] theorem edgeCount_polytime : ComputableInPolyTime
    (fun p : Nat × Nat=>edgeCount p.1 p.2) sizeEncoding encUnary := by unfold edgeCount; fun_prop
@[fun_prop] theorem faceCount_polytime : ComputableInPolyTime
    (fun p : Nat × Nat=>faceCount p.1 p.2) sizeEncoding encUnary := by unfold faceCount; fun_prop
@[fun_prop] theorem assemble_polytime : ComputableInPolyTime
    (fun p : (Nat × Nat) × Nat=>assemble p.1.1 p.1.2 p.2) indexEncoding encUnary := by
  unfold assemble horizontal vertical
  fun_prop
@[fun_prop] theorem faceNext_polytime : ComputableInPolyTime
    (fun p : (Nat × Nat) × Nat=>faceNext p.1.1 p.1.2 p.2) indexEncoding encUnary := by
  unfold faceNext
  fun_prop
@[fun_prop] theorem coordinates_polytime : ComputableInPolyTime
    (fun p : Nat × Nat=>coordinates p.1 p.2) sizeEncoding (encList encUnary) := by
  unfold coordinates
  fun_prop
@[fun_prop] theorem boundary_polytime : ComputableInPolyTime
    (fun p : Nat × Nat=>boundary p.1 p.2) sizeEncoding (encList encUnary) := by
  unfold boundary
  apply ComputableInPolyTime.mapWithInput (encA:=encUnary)
  · fun_prop
  · have hi := faceNext_polytime.comp (show ComputableInPolyTime
        (fun p : (Nat × Nat) × Nat=>(p.1,(coordinates p.1.1 p.1.2).idxOf p.2))
        indexEncoding indexEncoding by fun_prop)
    exact (ComputableInPolyTime.listGetD (encA:=encUnary) 0).comp
      ((show ComputableInPolyTime (fun p : (Nat × Nat) × Nat=>coordinates p.1.1 p.1.2)
        indexEncoding (encList encUnary) by fun_prop).prod hi)
@[fun_prop] theorem flip_polytime : ComputableInPolyTime flip encUnary encUnary := by unfold flip; fun_prop
@[fun_prop] theorem compile_polytime : ComputableInPolyTime
    (fun p : Nat × Nat=>compile p.1 p.2) sizeEncoding (encList encUnary) := by
  unfold compile
  fun_prop

#print axioms compile_polytime
end SourceCountingReduction.EncodedGridRotation
