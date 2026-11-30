import GluonHardness.CNFOrderedDegree
import GluonHardness.CNFOrderedRuntime
import GluonHardness.ISRegularizerDegree
import GluonHardness.ISRegularizerRuntime

/-! Supplied-order CNF graph followed by the actual cubic completion.
The successor certificate is a visible input condition; planarity is not asserted. -/
namespace SourceCountingReduction.CNFOrderedCubic
open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM CNFIndependentGraph CNFIndependentIncidence

def compile (x : EncodedOrderedCNF.Input) : EncodedISRegularizer.Input :=
  EncodedISRegularizer.compile (EncodedOrderedCNF.compile x)

theorem correct {φ : CNF Nat} {table : List Nat} (C : CNFOrderedSemantics.Certificate φ table) :
    (∃s : Nat → Bool,EdgeIndependent (compile (φ,table)).2.1 s ∧
      (compile (φ,table)).2.2≤selectedCount (compile (φ,table)).1 s) ↔ φ.Satisfiable :=
  (ISRegularizerSemantics.threshold_equivalence _ _ (CNFOrderedDegree.edge_valid C) _).trans
    (CNFOrderedSemantics.compiled_threshold C)

theorem cubic {φ : CNF Nat} {table : List Nat} (C : CNFOrderedSemantics.Certificate φ table)
    (hφ : ∀c∈φ,c.length≤3) (v : Fin (compile (φ,table)).1) :
    degree (compile (φ,table)).2.1 v.val=3 :=
  ISRegularizerDegree.degree_three _ _ (CNFOrderedDegree.edge_valid C)
    (CNFOrderedDegree.degree_le_three C hφ) v

theorem edges_valid {φ : CNF Nat} {table : List Nat} (C : CNFOrderedSemantics.Certificate φ table) :
    ISRegularizerSemantics.Valid (compile (φ,table)).1 (compile (φ,table)).2.1 :=
  ISRegularizerDegree.valid_graph _ _ (CNFOrderedDegree.edge_valid C)

theorem polytime : ComputableInPolyTime compile CNFOrderedRuntime.inputEncoding
    ISRegularizerRuntime.inputEncoding :=
  ISRegularizerRuntime.compile_polytime.comp CNFOrderedRuntime.compile_polytime

#print axioms correct
#print axioms cubic
#print axioms edges_valid
#print axioms polytime
end SourceCountingReduction.CNFOrderedCubic
