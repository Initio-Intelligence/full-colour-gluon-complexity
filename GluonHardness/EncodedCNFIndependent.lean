import GluonHardness.ExactOneToOrdinarySAT

/-! Executable occurrence-cycle graph. Vertex 3*o, 3*o+1 is the Boolean pair;
vertex 3*o+2 is the clause occurrence. Parallel edges are retained. -/
namespace SourceCountingReduction.EncodedCNFIndependent
open Cslib.Logic.PL
abbrev Occurrence := Nat × Literal Nat
abbrev Edge := Nat × Nat

def occurrences (φ : CNF Nat) : List Occurrence :=
  (List.range φ.length).flatMap (fun c => (φ.getD c []).map (fun l => (c,l)))

def block (os : List Occurrence) (v : Nat) : List Nat :=
  (List.range os.length).filter (fun o => decide ((os.getD o (0,(0,false))).2.1=v))

def nextOccurrence (os : List Occurrence) (o : Nat) : Nat :=
  let b := block os (os.getD o (0,(0,false))).2.1
  b.getD ((b.idxOf o+1)%b.length) 0

def pairEdge (o : Nat) : Edge := (3*o,3*o+1)
def cycleEdge (os : List Occurrence) (o : Nat) : Edge := (3*o+1,3*nextOccurrence os o)
def literalEdge (os : List Occurrence) (o : Nat) : Edge :=
  (3*o+2,3*o+(if (os.getD o (0,(0,false))).2.2 then 0 else 1))
def clauseEdges (os : List Occurrence) (o : Nat) : List Edge :=
  ((List.range os.length).filter (fun p => decide
    (o<p ∧ (os.getD o (0,(0,false))).1=(os.getD p (0,(0,false))).1))).map
      (fun p => (3*o+2,3*p+2))
def graph (os : List Occurrence) : List Edge :=
  (List.range os.length).flatMap (fun o =>
    [pairEdge o,cycleEdge os o,literalEdge os o]++clauseEdges os o)
def compile (φ : CNF Nat) : List Edge := graph (occurrences φ)
def threshold (φ : CNF Nat) : Nat := (occurrences φ).length+φ.length
end SourceCountingReduction.EncodedCNFIndependent
