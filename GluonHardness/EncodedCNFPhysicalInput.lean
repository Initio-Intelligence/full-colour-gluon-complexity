import GluonHardness.EncodedPlanarCubicInputSemantics
import GluonHardness.CNFOrderedCubic

/-! Executable supplied-order CNF to the physical evaluator input, with a
supplied correct base graph rotation table. Source order/table production is a
separate upstream obligation; all subsequent compilation and runtime are actual. -/
namespace SourceCountingReduction.EncodedCNFPhysicalInput
open Cslib.Logic.PL Turing.MultiTapeTM
abbrev Input := EncodedOrderedCNF.Input × List Nat
abbrev inputEncoding := encPair CNFOrderedRuntime.inputEncoding (encList encUnary)

def base (x : Input) : EncodedPlanarCubicInput.Input := (EncodedOrderedCNF.compile x.1,x.2)
def compile (x : Input) : ActualCoalitionEvaluator.Input := EncodedPlanarCubicInput.compile (base x)
def decide (f : SharedPhysicalQuery.Query → RationalInterpolationRuntime.Fraction) (x : Input) : Bool :=
  EncodedPlanarCubicInput.decide f (base x)

@[fun_prop] theorem base_polytime : ComputableInPolyTime base inputEncoding EncodedPlanarCubicInput.inputEncoding := by
  have hg := CNFOrderedRuntime.compile_polytime.comp
    (show ComputableInPolyTime (fun x : Input=>x.1) inputEncoding CNFOrderedRuntime.inputEncoding by fun_prop)
  exact hg.pair (show ComputableInPolyTime (fun x : Input=>x.2) inputEncoding (encList encUnary) by fun_prop)

theorem compile_polytime : ComputableInPolyTime compile inputEncoding ActualCoalitionEvaluatorRuntime.inputEncoding :=
  EncodedPlanarCubicInput.compile_polytime.comp base_polytime

theorem decide_polytime (f : SharedPhysicalQuery.Query → RationalInterpolationRuntime.Fraction)
    (hf : ComputableInPolyTime f SharedPhysicalQueryRuntime.queryEncoding RationalInterpolationRuntime.fractionEncoding) :
    ComputableInPolyTime (decide f) inputEncoding encBool :=
  (EncodedPlanarCubicInput.decide_polytime f hf).comp base_polytime

open Color.MedialNetwork VariableSubdivision SubdivisionInterpolation
open ISRegularizerSemantics CubicRegularizerRibbon CNFIndependentGraph

/-- The supplied base rotation is certified on the literal ordered-CNF edge
list. Correctness includes empty formulas and does not assume output planarity. -/
theorem decide_correct {φ : CNF Nat} {next : List Nat}
    (C : CNFOrderedSemantics.Certificate φ next) (hφ : ∀c∈φ,c.length≤3)
    (R : GraphRibbon (listedGraph (EncodedOrderedCNF.compile (φ,next)).1
      (EncodedOrderedCNF.compile (φ,next)).2.1 (CNFOrderedDegree.edge_valid C)))
    (table : List Nat)
    (ht : ∀d : Dart (EncodedOrderedCNF.compile (φ,next)).2.1.length,
      table.getD (finProdFinEquiv d).val 0=(finProdFinEquiv (R.rotation d)).val)
    (f : SharedPhysicalQuery.Query → RationalInterpolationRuntime.Fraction)
    (hf : ActualPrimalEvaluatorSemantics.Correct f) :
    decide f ((φ,next),table)=true ↔ φ.Satisfiable :=
  (EncodedPlanarCubicInput.decide_correct _ _ (CNFOrderedDegree.edge_valid C) R table ht
    (CNFOrderedDegree.degree_le_three C hφ) _ f hf).trans (CNFOrderedSemantics.compiled_threshold C)

#print axioms compile_polytime
#print axioms decide_polytime
#print axioms decide_correct
end SourceCountingReduction.EncodedCNFPhysicalInput
