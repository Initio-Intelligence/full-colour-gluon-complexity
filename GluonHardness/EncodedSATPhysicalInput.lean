import GluonHardness.EncodedCNFPhysicalInput
import GluonHardness.EncodedClauseOrder
import GluonHardness.EncodedCNFRibbon

/-! Original SAT preprocessing followed by the actual clause, ordered-CNF,
regularizer, and physical-input programs. The source variable successor table
and independent clause orientations are explicit temporary inputs. -/
namespace SourceCountingReduction.EncodedSATPhysicalInput
open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
attribute [local irreducible] SourceCountingReduction.compile ExactOneToOrdinarySAT.fromSAT
  EncodedCNFIndependent.occurrences EncodedClauseRibbon.compile EncodedClauseOrder.compile
  EncodedCNFRibbon.compile EncodedCNFPhysicalInput.compile EncodedCNFPhysicalInput.decide
abbrev Input := CNF Nat × (List Nat × List Bool)
abbrev inputEncoding := encPair encCNF EncodedClauseRibbon.inputEncoding

def next (x : Input) : List Nat := EncodedClauseRibbon.compile x.2.1 x.2.2
def clauses (x : Input) : List Nat := EncodedClauseOrder.compile x.2.2
def ordinary (x : Input) : CNF Nat := ExactOneToOrdinarySAT.fromSAT x.1
def baseRotation (x : Input) : List Nat :=
  EncodedCNFRibbon.compile (EncodedCNFIndependent.occurrences (ordinary x)) (next x) (clauses x)
def prepared (x : Input) : EncodedCNFPhysicalInput.Input := ((ordinary x,next x),baseRotation x)
def compile (x : Input) : ActualCoalitionEvaluator.Input := EncodedCNFPhysicalInput.compile (prepared x)
def decide (f : SharedPhysicalQuery.Query → RationalInterpolationRuntime.Fraction) (x : Input) : Bool :=
  EncodedCNFPhysicalInput.decide f (prepared x)

@[fun_prop] theorem next_polytime : ComputableInPolyTime next inputEncoding (encList encUnary) :=
  EncodedClauseRibbon.compile_polytime.comp (ComputableInPolyTime.snd encCNF EncodedClauseRibbon.inputEncoding)
@[fun_prop] theorem clauses_polytime : ComputableInPolyTime clauses inputEncoding (encList encUnary) :=
  EncodedClauseOrder.compile_polytime.comp (show ComputableInPolyTime (fun x : Input=>x.2.2)
    inputEncoding (encList encBool) by fun_prop)
@[fun_prop] theorem ordinary_polytime : ComputableInPolyTime ordinary inputEncoding encCNF :=
  ExactOneToOrdinarySAT.fromSAT_polytime.comp (ComputableInPolyTime.fst encCNF EncodedClauseRibbon.inputEncoding)

@[fun_prop] theorem baseRotation_polytime : ComputableInPolyTime baseRotation inputEncoding (encList encUnary) := by
  have ho := CNFIndependentRuntime.occurrences_polytime.comp ordinary_polytime
  have hp : ComputableInPolyTime (fun x : Input=>(next x,clauses x)) inputEncoding
      (encPair (encList encUnary) (encList encUnary)) := next_polytime.pair clauses_polytime
  exact EncodedCNFRibbon.compile_polytime.comp (ho.pair hp)

@[fun_prop] theorem prepared_polytime : ComputableInPolyTime prepared inputEncoding EncodedCNFPhysicalInput.inputEncoding := by
  have hp : ComputableInPolyTime (fun x : Input=>(ordinary x,next x)) inputEncoding
      CNFOrderedRuntime.inputEncoding := ordinary_polytime.pair next_polytime
  exact hp.pair baseRotation_polytime

theorem compile_polytime : ComputableInPolyTime compile inputEncoding ActualCoalitionEvaluatorRuntime.inputEncoding :=
  EncodedCNFPhysicalInput.compile_polytime.comp prepared_polytime

theorem decide_polytime (f : SharedPhysicalQuery.Query → RationalInterpolationRuntime.Fraction)
    (hf : ComputableInPolyTime f SharedPhysicalQueryRuntime.queryEncoding RationalInterpolationRuntime.fractionEncoding) :
    ComputableInPolyTime (decide f) inputEncoding encBool :=
  (EncodedCNFPhysicalInput.decide_polytime f hf).comp prepared_polytime

#print axioms compile_polytime
#print axioms decide_polytime
end SourceCountingReduction.EncodedSATPhysicalInput
