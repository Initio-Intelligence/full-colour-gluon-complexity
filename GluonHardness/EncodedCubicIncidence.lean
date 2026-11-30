import GluonHardness.EncodedCoalition
import GluonHardness.EncodedCNFIndependent

/-! A total, finite-list incidence producer. Darts are numbered 2*edge+side.
The first incident dart is port zero; its rotation successor is port one. -/
namespace SourceCountingReduction.EncodedCubicIncidence
open EncodedCNFIndependent
abbrev Input := Nat × (List Edge × List Nat)

def label (es : List Edge) (d : Nat) : Nat :=
  if d%2=0 then (es.getD (d/2) (0,0)).1 else (es.getD (d/2) (0,0)).2

def labels (es : List Edge) : List Nat :=
  (List.range (es.length*2)).map (label es)

def representative (es : List Edge) (v : Nat) : Nat := (labels es).idxOf v

def port (es : List Edge) (table : List Nat) (d : Nat) : Nat :=
  let a := representative es (label es d)
  if d=a then 0 else if d=table.getD a 0 then 1 else 2

def compile (x : Input) : EncodedCoalition.Input :=
  ((x.1,x.2.1.length),(List.range (x.2.1.length*2)).map
    (fun d => (label x.2.1 d,port x.2.1 x.2.2 d)))
end SourceCountingReduction.EncodedCubicIncidence
