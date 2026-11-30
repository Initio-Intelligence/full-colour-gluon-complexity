import GluonHardness.CountingGlobalGraphCore
import GluonHardness.EncodedCountingColorMixerStrip
import GluonHardness.EncodedCoalitionRuntime

/-! Total native endpoint/class compiler for the literal global counting graph.
The source is the existing unary incidence-array input; the strip parameter is
unary as well. The rotation table is assembled by the separate topology lane. -/
namespace EncodedCountingGlobalGraph
open Turing.MultiTapeTM SourceCountingReduction
abbrev Input := EncodedCoalition.Input × Nat
abbrev inputEncoding := encPair EncodedCoalitionRuntime.inputEncoding encUnary
abbrev Output := Nat × (List (Nat × Nat) × List Nat)
abbrev outputEncoding := encPair encUnary
  (encPair (encList EncodedCoalitionRuntime.pairEncoding) (encList encUnary))

def wheelTable : List EncodedCoalition.Edge := List.ofFn (fun i : Fin 55=>
  (((CountingWheelGraph.graph.left i).val,(CountingWheelGraph.graph.right i).val),
    (CountingWheelGraph.classes i).val))

def stripEdges (r : Nat) : Nat := 16*(2*r-1+1)
def vertices (x : Input) : Nat := x.1.1.1*7+(x.1.1.2*14+(x.1.1.2*2)*(12*x.2-2))
def edgeCount (x : Input) : Nat := x.1.1.1*55+(x.1.1.2*37+(x.1.1.2*2)*stripEdges x.2)

def stripVertex (x : Input) (d v : Nat) : Nat :=
  let vp := x.1.2.getD d (0,0)
  if v=0 ∨ v=1 then
    7*vp.1+EncodedCoalition.corner (if (d%2=0 ∧ v=0) ∨ (d%2≠0 ∧ v=1) then vp.2 else (vp.2+1)%3)
  else if v=12*x.2-1 ∨ v=12*x.2-4 then
    x.1.1.1*7+(d/2)*14+(if d%2=0 then 0 else 6)+(if v=12*x.2-1 then 0 else 1)
  else x.1.1.1*7+x.1.1.2*14+d*(12*x.2-2)+
    (if v<12*x.2-4 then v-2 else if v<12*x.2-1 then v-3 else v-4)

def wheelEntry (v i : Nat) : EncodedCoalition.Edge :=
  let a := wheelTable.getD i ((0,0),0)
  ((v*7+a.1.1,v*7+a.1.2),a.2)
def chainEntry (N e i : Nat) : EncodedCoalition.Edge :=
  let a := EncodedCoalition.chain.getD i ((0,0),0)
  ((N*7+e*14+a.1.1,N*7+e*14+a.1.2),a.2)
def stripEntry (x : Input) (d i : Nat) : EncodedCoalition.Edge :=
  let a := EncodedCountingColorMixerStrip.edge i
  ((stripVertex x d a.1,stripVertex x d a.2),
    EncodedCountingColorMixerStrip.classTable.getD (i%16) 0)
def entry (x : Input) (i : Nat) : EncodedCoalition.Edge :=
  if i<x.1.1.1*55 then wheelEntry (i/55) (i%55)
  else if i<x.1.1.1*55+x.1.1.2*37 then
    chainEntry x.1.1.1 ((i-x.1.1.1*55)/37) ((i-x.1.1.1*55)%37)
  else stripEntry x ((i-(x.1.1.1*55+x.1.1.2*37))/stripEdges x.2)
    ((i-(x.1.1.1*55+x.1.1.2*37))%stripEdges x.2)

def data (x : Input) : List EncodedCoalition.Edge := (List.range (edgeCount x)).map (entry x)
def compile (x : Input) : Output := (vertices x,((data x).map Prod.fst,(data x).map Prod.snd))

end EncodedCountingGlobalGraph
