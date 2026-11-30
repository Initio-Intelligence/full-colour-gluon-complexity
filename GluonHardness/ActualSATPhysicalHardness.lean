import GluonHardness.EncodedActualSourceOrders
import GluonHardness.EncodedSATPhysicalInputSemantics
import Complexity.Computability.Complexity.CookLevin.Completeness

/-! The complete deterministic reduction from unrestricted SAT to the physical
observable evaluator. Source drawing, source orders, graph rotations and cubic
regularization are computed internally. Only the physical evaluator's accuracy
and polynomial runtime remain assumptions in the complexity consequence. -/
namespace SourceCountingReduction.ActualSATPhysicalHardness
open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
attribute [local irreducible] EncodedActualSourceOrders.compile EncodedSATPhysicalInput.compile
  EncodedSATPhysicalInput.decide SourceCountingReduction.compile
set_option maxHeartbeats 1000000

/-- Original SAT plus the internally computed source-order data. -/
def prepared (φ : CNF Nat) : EncodedSATPhysicalInput.Input :=
  (φ,EncodedActualSourceOrders.compile φ)

/-- The actual physical interpolation input produced from unrestricted SAT. -/
def compile (φ : CNF Nat) : ActualCoalitionEvaluator.Input :=
  EncodedSATPhysicalInput.compile (prepared φ)

/-- Deterministic SAT decision by the complete physical recovery program. -/
def decide (f : SharedPhysicalQuery.Query → RationalInterpolationRuntime.Fraction)
    (φ : CNF Nat) : Bool :=
  EncodedSATPhysicalInput.decide f (prepared φ)

theorem prepared_polytime : ComputableInPolyTime prepared encCNF
    EncodedSATPhysicalInput.inputEncoding :=
  (show ComputableInPolyTime (fun φ : CNF Nat=>φ) encCNF encCNF by fun_prop).pair
    EncodedActualSourceOrders.compile_polytime

theorem compile_polytime : ComputableInPolyTime compile encCNF
    ActualCoalitionEvaluatorRuntime.inputEncoding :=
  EncodedSATPhysicalInput.compile_polytime.comp prepared_polytime

theorem decide_polytime (f : SharedPhysicalQuery.Query → RationalInterpolationRuntime.Fraction)
    (hf : ComputableInPolyTime f SharedPhysicalQueryRuntime.queryEncoding
      RationalInterpolationRuntime.fractionEncoding) :
    ComputableInPolyTime (decide f) encCNF encBool :=
  (EncodedSATPhysicalInput.decide_polytime f hf).comp prepared_polytime

/-- No source order, drawing, graph or planarity certificate is an input premise. -/
theorem decide_correct (f : SharedPhysicalQuery.Query → RationalInterpolationRuntime.Fraction)
    (hf : ActualPrimalEvaluatorSemantics.Correct f) (φ : CNF Nat) :
    decide f φ=true ↔ φ.Satisfiable :=
  EncodedSATPhysicalInput.decide_correct φ
    (EncodedActualSourceOrders.compile φ).1 (EncodedActualSourceOrders.compile φ).2
    (EncodedActualSourceOrders.reversals_length φ)
    (EncodedActualSourceOrders.reversals_lookup φ)
    (EncodedActualSourceOrders.variableTable_lookup φ) f hf

/-- An accurate polynomial-time physical evaluator puts unrestricted SAT in P. -/
theorem SAT_mem_P (f : SharedPhysicalQuery.Query → RationalInterpolationRuntime.Fraction)
    (hcorrect : ActualPrimalEvaluatorSemantics.Correct f)
    (htime : ComputableInPolyTime f SharedPhysicalQueryRuntime.queryEncoding
      RationalInterpolationRuntime.fractionEncoding) : SAT ∈ P encCNF :=
  ⟨decide f,decide_polytime f htime,fun φ=>(decide_correct f hcorrect φ).symm⟩

/-- Deterministic physical evaluation with the stated relative-accuracy contract
in polynomial time implies P = NP for every binary instance encoding. -/
theorem P_eq_NP (f : SharedPhysicalQuery.Query → RationalInterpolationRuntime.Fraction)
    (hcorrect : ActualPrimalEvaluatorSemantics.Correct f)
    (htime : ComputableInPolyTime f SharedPhysicalQueryRuntime.queryEncoding
      RationalInterpolationRuntime.fractionEncoding)
    {α : Type} (enc : α ↪ List Bool) : P enc=NP enc :=
  CookLevin.SAT_npComplete.P_eq_NP_of_mem_P (SAT_mem_P f hcorrect htime) enc

#print axioms decide_correct
#print axioms decide_polytime
#print axioms P_eq_NP
end SourceCountingReduction.ActualSATPhysicalHardness
