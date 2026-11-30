import GluonHardness.ActualCoalitionEvaluator
import GluonHardness.EncodedCoalitionRuntime
import GluonHardness.ActualPrimalEvaluatorRuntime
import GluonHardness.ActualCoalitionParametersRuntime
namespace SourceCountingReduction.ActualCoalitionEvaluatorRuntime
open Turing.MultiTapeTM ActualCoalitionEvaluator RationalInterpolationRuntime
abbrev inputEncoding := encPair EncodedCoalitionRuntime.inputEncoding encUnary
abbrev sampleEncoding := encPair EncodedCoalitionRuntime.outputEncoding encUnary
set_option maxHeartbeats 300000

@[fun_prop] theorem classPower_polytime : ComputableInPolyTime
    (fun p : Nat × Nat => classPower p.1 p.2) (encPair encUnary encUnary) encUnary := by
  unfold classPower
  simp only [pow_succ,pow_zero]
  fun_prop
@[fun_prop] theorem subdivisionInput_polytime : ComputableInPolyTime
    (fun p : EncodedCoalition.Output × Nat => subdivisionInput p.1 p.2)
    sampleEncoding EncodedSubdivisionRuntime.inputEncoding := by
  unfold subdivisionInput
  fun_prop
@[fun_prop] theorem sampleGraph_polytime : ComputableInPolyTime
    (fun p : EncodedCoalition.Output × Nat => sampleGraph p.1 p.2)
    sampleEncoding EncodedSubdivisionRuntime.outputEncoding :=
  EncodedSubdivisionRuntime.compile_polytime.comp subdivisionInput_polytime
@[fun_prop] theorem physicalInput_polytime : ComputableInPolyTime physicalInput
    EncodedSubdivisionRuntime.outputEncoding ActualPrimalEvaluatorRuntime.inputEncoding := by
  unfold physicalInput
  fun_prop
@[fun_prop] theorem count_polytime (f : SharedPhysicalQuery.Query → Fraction)
    (hf : ComputableInPolyTime f SharedPhysicalQueryRuntime.queryEncoding fractionEncoding) :
    ComputableInPolyTime (count f) EncodedSubdivisionRuntime.outputEncoding fractionEncoding := by
  have h := (ActualPrimalEvaluatorRuntime.recover_polytime f hf).comp physicalInput_polytime
  unfold count
  fun_prop
@[fun_prop] theorem answers_polytime (f : SharedPhysicalQuery.Query → Fraction)
    (hf : ComputableInPolyTime f SharedPhysicalQueryRuntime.queryEncoding fractionEncoding) :
    ComputableInPolyTime (answers f) EncodedCoalitionRuntime.outputEncoding (encList fractionEncoding) := by
  unfold answers
  apply ComputableInPolyTime.mapWithInput (encA := encUnary)
  · fun_prop
  · exact (count_polytime f hf).comp sampleGraph_polytime

theorem decide_polytime (f : SharedPhysicalQuery.Query → Fraction)
    (hf : ComputableInPolyTime f SharedPhysicalQueryRuntime.queryEncoding fractionEncoding) :
    ComputableInPolyTime (decide f) inputEncoding encBool := by
  have hg := EncodedCoalitionRuntime.compile_polytime.comp (show ComputableInPolyTime
    (fun x : Input => x.1) inputEncoding EncodedCoalitionRuntime.inputEncoding by fun_prop)
  have ha := (answers_polytime f hf).comp hg
  have hp : ComputableInPolyTime (fun x : Input =>
      ((x.1.1,x.2),((EncodedCoalition.compile x.1).2.2.1,answers f (EncodedCoalition.compile x.1))))
      inputEncoding ActualCoalitionParametersRuntime.inputEncoding := by fun_prop
  exact ActualCoalitionParametersRuntime.decide_polytime.comp hp
#print axioms decide_polytime
end SourceCountingReduction.ActualCoalitionEvaluatorRuntime
