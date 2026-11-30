import GluonHardness.CNFIndependentIncidence
import GluonHardness.CNFIndependentRuntime

/-! A uniform SAT-to-subcubic-independent-set compiler. No planar embedding
is asserted; its construction and compatibility with occurrence orders remain separate. -/
namespace SourceCountingReduction.SATIndependentReduction
open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open EncodedCNFIndependent CNFIndependentGraph CNFIndependentIncidence CNFIndependentRuntime

attribute [local irreducible] ExactOneToOrdinarySAT.fromSAT SourceCountingReduction.compile

abbrev Output := Nat × (List Edge × Nat)
abbrev outputEncoding := encPair encUnary (encPair graphEncoding encUnary)

def output (φ : CNF Nat) : Output :=
  (3*(EncodedCNFIndependent.occurrences φ).length,EncodedCNFIndependent.compile φ,threshold φ)

def fromSAT (φ : CNF Nat) : Output := output (ExactOneToOrdinarySAT.fromSAT φ)

theorem output_correct (φ : CNF Nat) :
    (∃ s : Nat → Bool,EdgeIndependent (output φ).2.1 s ∧
      (output φ).2.2≤selectedCount (output φ).1 s) ↔ φ.Satisfiable := compiled_threshold φ

theorem fromSAT_correct (φ : CNF Nat) :
    (∃ s : Nat → Bool,EdgeIndependent (fromSAT φ).2.1 s ∧
      (fromSAT φ).2.2≤selectedCount (fromSAT φ).1 s) ↔ φ.Satisfiable :=
  (output_correct _).trans (ExactOneToOrdinarySAT.fromSAT_satisfiable φ)

theorem fromSAT_subcubic (φ : CNF Nat) (v : Fin (fromSAT φ).1) :
    degree (fromSAT φ).2.1 v.val≤3 := by
  apply degree_le_three
  intro c hc
  simp only [ExactOneToOrdinarySAT.fromSAT] at hc
  have h := ExactOneToOrdinarySAT.output_clause_length (SourceCountingReduction.compile φ).1
    (fun d hd => ((SourceCountingReduction.syntax_compile φ).1 d hd).1) c hc
  omega

theorem fromSAT_edges (φ : CNF Nat) (e : Edge) (he : e∈(fromSAT φ).2.1) :
    e.1<(fromSAT φ).1 ∧ e.2<(fromSAT φ).1 ∧ e.1≠e.2 := edge_valid _ e he

theorem output_polytime : ComputableInPolyTime output encCNF outputEncoding := by
  unfold output
  fun_prop

theorem fromSAT_polytime : ComputableInPolyTime fromSAT encCNF outputEncoding :=
  output_polytime.comp ExactOneToOrdinarySAT.fromSAT_polytime

#print axioms output_correct
#print axioms fromSAT_correct
#print axioms fromSAT_subcubic
#print axioms fromSAT_edges
#print axioms output_polytime
#print axioms fromSAT_polytime
end SourceCountingReduction.SATIndependentReduction
