import GluonHardness.SATIndependentReduction
import GluonHardness.ISRegularizerDegree
import GluonHardness.ISRegularizerRuntime

/-! Actual polynomial SAT-to-cubic-multigraph independent-set threshold compiler.
This statement is not a planar source theorem. -/
namespace SourceCountingReduction.SATCubicReduction
open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open CNFIndependentGraph CNFIndependentIncidence ISRegularizerSemantics

attribute [local irreducible] SATIndependentReduction.fromSAT

def fromSAT (φ : CNF Nat) : EncodedISRegularizer.Input :=
  EncodedISRegularizer.compile (SATIndependentReduction.fromSAT φ)

theorem correct (φ : CNF Nat) :
    (∃s : Nat → Bool,EdgeIndependent (fromSAT φ).2.1 s ∧
      (fromSAT φ).2.2≤selectedCount (fromSAT φ).1 s) ↔ φ.Satisfiable :=
  (ISRegularizerSemantics.threshold_equivalence _ _ (SATIndependentReduction.fromSAT_edges φ) _).trans
    (SATIndependentReduction.fromSAT_correct φ)

theorem cubic (φ : CNF Nat) (v : Fin (fromSAT φ).1) : degree (fromSAT φ).2.1 v.val=3 :=
  ISRegularizerDegree.degree_three _ _ (SATIndependentReduction.fromSAT_edges φ)
    (SATIndependentReduction.fromSAT_subcubic φ) v

theorem edges_valid (φ : CNF Nat) : Valid (fromSAT φ).1 (fromSAT φ).2.1 :=
  ISRegularizerDegree.valid_graph _ _ (SATIndependentReduction.fromSAT_edges φ)

theorem polytime : ComputableInPolyTime fromSAT Cslib.Complexity.encCNF
    ISRegularizerRuntime.inputEncoding :=
  ISRegularizerRuntime.compile_polytime.comp SATIndependentReduction.fromSAT_polytime

#print axioms correct
#print axioms cubic
#print axioms edges_valid
#print axioms polytime
end SourceCountingReduction.SATCubicReduction
