import GluonHardness.EncodedCubicIncidence
import GluonHardness.EncodedISRegularizer

/-! Executable rotation-table splicing for the unchanged degree-deficit graph
compiler. Every attachment appends eight edges and sixteen numbered darts. -/
namespace SourceCountingReduction.EncodedRegularizerRotation
open EncodedCNFIndependent EncodedISRegularizer
abbrev Input := Nat × (List Edge × List Nat)
abbrev State := Nat × List Nat

def tileNext : List Nat := [15,6,0,8,1,12,4,11,10,5,3,13,9,7,14,2]

def attachNext (m a : Nat) (table : List Nat) (d : Nat) : Nat :=
  if d<m*2 then
    let t := table.getD d 0
    if t=a then m*2+14 else t
  else if d-m*2=14 then a else m*2+tileNext.getD (d-m*2) 0

def attachTable (m a : Nat) (table : List Nat) : List Nat :=
  (List.range ((m+8)*2)).map (attachNext m a table)

def graphPrefix (N : Nat) (es : List Edge) (k : Nat) : List Edge :=
  es ++ (List.range k).flatMap
    (fun d => gadgetEdges N ((deficits N es).getD d 0) d)

def step (x : Input) (s : State) : State :=
  let es := graphPrefix x.1 x.2.1 s.1
  let a := EncodedCubicIncidence.representative es ((deficits x.1 x.2.1).getD s.1 0)
  (s.1+1,attachTable es.length a s.2)

def state (x : Input) (k : Nat) : State := (step x)^[k] (0,x.2.2)

def compile (x : Input) : List Nat := (state x (deficits x.1 x.2.1).length).2
end SourceCountingReduction.EncodedRegularizerRotation
