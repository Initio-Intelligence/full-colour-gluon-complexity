import GluonHardness.EncodedCNFIndependent

/-! Literal degree-deficit completion, preserving edge multiplicities. -/
namespace SourceCountingReduction.EncodedISRegularizer
open EncodedCNFIndependent

def edgeDegree (es : List Edge) (v : Nat) : Nat :=
  (es.filter (fun e => decide (e.1=v))).length+(es.filter (fun e => decide (e.2=v))).length

def deficits (N : Nat) (es : List Edge) : List Nat :=
  (List.range N).flatMap (fun v => List.replicate (3-edgeDegree es v) v)

def localEdges : List Edge := [(0,1),(0,2),(1,3),(1,4),(2,3),(2,4),(3,4)]

def gadgetEdges (N v d : Nat) : List Edge :=
  localEdges.map (fun e => (N+5*d+e.1,N+5*d+e.2)) ++ [(v,N+5*d)]

def graph (N : Nat) (es : List Edge) : List Edge :=
  es ++ (List.range (deficits N es).length).flatMap
    (fun d => gadgetEdges N ((deficits N es).getD d 0) d)

abbrev Input := Nat × (List Edge × Nat)

def compile (x : Input) : Input :=
  (x.1+5*(deficits x.1 x.2.1).length,graph x.1 x.2.1,x.2.2+2*(deficits x.1 x.2.1).length)

end SourceCountingReduction.EncodedISRegularizer
