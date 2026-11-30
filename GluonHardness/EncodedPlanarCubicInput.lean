import GluonHardness.EncodedRegularizerRotationRuntime
import GluonHardness.EncodedCubicIncidenceRuntime
import GluonHardness.ISRegularizerRuntime
import GluonHardness.ActualCoalitionEvaluatorRuntime

/-! Executable literal regularizer, numeric rotation, and physical-incidence
input composition. A base rotation table is an explicit input. -/
namespace SourceCountingReduction.EncodedPlanarCubicInput
open Turing.MultiTapeTM
abbrev Input := EncodedISRegularizer.Input × List Nat
abbrev inputEncoding := encPair ISRegularizerRuntime.inputEncoding (encList encUnary)

def rotationInput (x : Input) : EncodedRegularizerRotation.Input :=
  (x.1.1,x.1.2.1,x.2)

def incidenceInput (x : Input) : EncodedCubicIncidence.Input :=
  let g := EncodedISRegularizer.compile x.1
  (g.1,g.2.1,EncodedRegularizerRotation.compile (rotationInput x))

def compile (x : Input) : ActualCoalitionEvaluator.Input :=
  (EncodedCubicIncidence.compile (incidenceInput x),(EncodedISRegularizer.compile x.1).2.2)

@[fun_prop] theorem rotationInput_polytime : ComputableInPolyTime rotationInput inputEncoding
    EncodedRegularizerRotationRuntime.inputEncoding := by unfold rotationInput; fun_prop

@[fun_prop] theorem incidenceInput_polytime : ComputableInPolyTime incidenceInput inputEncoding
    EncodedCubicIncidenceRuntime.inputEncoding := by
  have hg := ISRegularizerRuntime.compile_polytime.comp
    (show ComputableInPolyTime (fun x : Input=>x.1) inputEncoding ISRegularizerRuntime.inputEncoding by fun_prop)
  have hr := EncodedRegularizerRotationRuntime.compile_polytime.comp rotationInput_polytime
  have hn := (ComputableInPolyTime.fst encUnary (encPair CNFIndependentRuntime.graphEncoding encUnary)).comp hg
  have he := (ComputableInPolyTime.fst CNFIndependentRuntime.graphEncoding encUnary).comp
    ((ComputableInPolyTime.snd encUnary (encPair CNFIndependentRuntime.graphEncoding encUnary)).comp hg)
  have hp : ComputableInPolyTime
      (fun x : Input => ((EncodedISRegularizer.compile x.1).2.1,
        EncodedRegularizerRotation.compile (rotationInput x))) inputEncoding
      (encPair CNFIndependentRuntime.graphEncoding (encList encUnary)) := he.pair hr
  exact hn.pair hp

theorem compile_polytime : ComputableInPolyTime compile inputEncoding
    ActualCoalitionEvaluatorRuntime.inputEncoding := by
  have hi := EncodedCubicIncidenceRuntime.compile_polytime.comp incidenceInput_polytime
  have hg := ISRegularizerRuntime.compile_polytime.comp
    (show ComputableInPolyTime (fun x : Input=>x.1) inputEncoding ISRegularizerRuntime.inputEncoding by fun_prop)
  unfold compile
  fun_prop

def decide (f : SharedPhysicalQuery.Query → RationalInterpolationRuntime.Fraction) (x : Input) : Bool :=
  if x.1.1=0 then (x.1.2.2==0) else ActualCoalitionEvaluator.decide f (compile x)

theorem decide_polytime (f : SharedPhysicalQuery.Query → RationalInterpolationRuntime.Fraction)
    (hf : ComputableInPolyTime f SharedPhysicalQueryRuntime.queryEncoding RationalInterpolationRuntime.fractionEncoding) :
    ComputableInPolyTime (decide f) inputEncoding encBool := by
  have hh := (ActualCoalitionEvaluatorRuntime.decide_polytime f hf).comp compile_polytime
  unfold decide
  fun_prop

#print axioms decide_polytime
#print axioms compile_polytime
end SourceCountingReduction.EncodedPlanarCubicInput
