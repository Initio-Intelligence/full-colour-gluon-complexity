import GluonHardness.EncodedCNFIndependent

/-! Occurrence graph with a supplied, executable successor table. -/
namespace SourceCountingReduction.EncodedOrderedCNF
open Cslib.Logic.PL EncodedCNFIndependent

def cycleEdge (table : List Nat) (o : Nat) : Edge := (3*o+1,3*table.getD o 0)
def graph (os : List Occurrence) (table : List Nat) : List Edge :=
  (List.range os.length).flatMap (fun o =>
    [pairEdge o,cycleEdge table o,literalEdge os o]++clauseEdges os o)
abbrev Input := CNF Nat × List Nat
abbrev Output := Nat × (List Edge × Nat)
def compile (x : Input) : Output :=
  (3*(EncodedCNFIndependent.occurrences x.1).length,
    graph (EncodedCNFIndependent.occurrences x.1) x.2,threshold x.1)
end SourceCountingReduction.EncodedOrderedCNF
