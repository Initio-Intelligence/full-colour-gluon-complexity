import Mathlib.Data.List.Range
import Mathlib.Data.List.Defs

/-! Literal list-based subdivision compiler. All indices and local path sizes
are naturals; malformed inputs are interpreted with the displayed defaults.
No correctness or runtime promise for malformed source rotations is needed to
execute this total function. -/
namespace EncodedSubdivision

abbrev Pair := Nat × Nat
abbrev Input := Nat × (List Pair × (List Nat × List Nat))
abbrev Output := Nat × (List Pair × List Nat)

def blocks (sizes : List Nat) : List Pair :=
  (List.range sizes.length).flatMap (fun i => (List.range (sizes[i]?.getD 0)).map (fun j => (i,j)))
def lengths (extra : List Nat) : List Nat := extra.map (fun n => n+1)
def segmentIndex (extra : List Nat) (i j : Nat) : Nat := (blocks (lengths extra)).idxOf (i,j)
def internalIndex (v : Nat) (extra : List Nat) (i j : Nat) : Nat := v+(blocks extra).idxOf (i,j)
def vertexCount (v : Nat) (extra : List Nat) : Nat := v+(blocks extra).length

def endpoint (v : Nat) (edges : List Pair) (extra : List Nat) (i j : Nat) : Nat :=
  if j=0 then (edges[i]?.getD (0,0)).1
  else if j=(extra[i]?.getD 0)+1 then (edges[i]?.getD (0,0)).2
  else internalIndex v extra i (j-1)

def edgeList (v : Nat) (edges : List Pair) (extra : List Nat) : List Pair :=
  (blocks (lengths extra)).map (fun p => (endpoint v edges extra p.1 p.2,endpoint v edges extra p.1 (p.2+1)))

def embedOld (extra : List Nat) (d : Nat) : Nat :=
  if d%2=0 then 2*segmentIndex extra (d/2) 0
  else 2*segmentIndex extra (d/2) (extra[d/2]?.getD 0)+1

def rotationZero (extra sourceRotation : List Nat) (i j : Nat) : Nat :=
  if j=0 then embedOld extra (sourceRotation[2*i]?.getD 0)
  else 2*segmentIndex extra i (j-1)+1

def rotationOne (extra sourceRotation : List Nat) (i j : Nat) : Nat :=
  if j=extra[i]?.getD 0 then embedOld extra (sourceRotation[2*i+1]?.getD 0)
  else 2*segmentIndex extra i (j+1)

def rotationTable (extra sourceRotation : List Nat) : List Nat :=
  (blocks (lengths extra)).flatMap (fun p =>
    [rotationZero extra sourceRotation p.1 p.2,rotationOne extra sourceRotation p.1 p.2])

def compile (p : Input) : Output :=
  (vertexCount p.1 p.2.2.1,(edgeList p.1 p.2.1 p.2.2.1,rotationTable p.2.2.1 p.2.2.2))

end EncodedSubdivision
