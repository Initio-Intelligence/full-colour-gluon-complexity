import GluonHardness.EncodedCountingGlobalGraphRibbon
import GluonHardness.ActualCountingSampleBatchSemantics

/-! Native compilation of every mixer sample from one source incidence array.
The rotation producer is an explicit parameter, to be discharged by the global
topology compiler. Every other graph and sample parameter is computed here. -/
namespace EncodedCountingGlobalGraphBatch
open Turing.MultiTapeTM SourceCountingReduction
abbrev Input := EncodedCoalition.Input × Nat
abbrev inputEncoding := encPair EncodedCoalitionRuntime.inputEncoding encUnary

def sampleInput (x : Input) (i : Nat) : EncodedCountingGlobalGraph.Input := (x.1,i+1)
def sample (rotation : EncodedCountingGlobalGraph.Input → List Nat) (x : Input) (i : Nat) :
    EncodedCoalition.Output :=
  EncodedCountingGlobalGraphRibbon.compile (sampleInput x i,rotation (sampleInput x i))
def datas (rotation : EncodedCountingGlobalGraph.Input → List Nat) (x : Input) : List EncodedCoalition.Output :=
  (List.range (2*x.1.1.2+1)).map (sample rotation x)
def compile (rotation : EncodedCountingGlobalGraph.Input → List Nat) (x : Input) : ActualCountingSampleBatch.Input :=
  ((x.1.1.1,x.1.1.2,x.2),datas rotation x)

set_option maxHeartbeats 500000
attribute [local irreducible] EncodedCountingGlobalGraphRibbon.compile

@[fun_prop] theorem sampleInput_polytime : ComputableInPolyTime
    (fun p : Input×Nat=>sampleInput p.1 p.2) (encPair inputEncoding encUnary)
    EncodedCountingGlobalGraph.inputEncoding := by
  unfold sampleInput
  fun_prop

theorem sample_polytime (rotation : EncodedCountingGlobalGraph.Input → List Nat)
    (hrot : ComputableInPolyTime rotation EncodedCountingGlobalGraph.inputEncoding (encList encUnary)) :
    ComputableInPolyTime (fun p : Input×Nat=>sample rotation p.1 p.2)
      (encPair inputEncoding encUnary) EncodedCoalitionRuntime.outputEncoding := by
  have harg : ComputableInPolyTime
      (fun p : Input×Nat=>(sampleInput p.1 p.2,rotation (sampleInput p.1 p.2)))
      (encPair inputEncoding encUnary) EncodedCountingGlobalGraphRibbon.inputEncoding :=
    sampleInput_polytime.prod (hrot.comp sampleInput_polytime)
  have hh := EncodedCountingGlobalGraphRibbon.compile_polytime.comp harg
  simpa only [sample,Function.comp_def] using hh

theorem datas_polytime (rotation : EncodedCountingGlobalGraph.Input → List Nat)
    (hrot : ComputableInPolyTime rotation EncodedCountingGlobalGraph.inputEncoding (encList encUnary)) :
    ComputableInPolyTime (datas rotation) inputEncoding (encList EncodedCoalitionRuntime.outputEncoding) := by
  unfold datas
  apply ComputableInPolyTime.mapWithInput (encA:=encUnary)
  · fun_prop
  · exact sample_polytime rotation hrot

theorem compile_polytime (rotation : EncodedCountingGlobalGraph.Input → List Nat)
    (hrot : ComputableInPolyTime rotation EncodedCountingGlobalGraph.inputEncoding (encList encUnary)) :
    ComputableInPolyTime (compile rotation) inputEncoding ActualCountingSampleBatch.inputEncoding := by
  have hp : ComputableInPolyTime (fun x : Input=>(x.1.1.1,x.1.1.2,x.2)) inputEncoding
      ActualCountingNormalization.parametersEncoding := by fun_prop
  exact hp.prod (datas_polytime rotation hrot)

theorem datas_length (rotation : EncodedCountingGlobalGraph.Input → List Nat) (x : Input) :
    (datas rotation x).length=2*x.1.1.2+1 := by simp [datas]

theorem datas_lookup (rotation : EncodedCountingGlobalGraph.Input → List Nat) (x : Input)
    (i : Fin (2*x.1.1.2+1)) :
    (datas rotation x).getD i.val ActualCountingSampleBatch.emptyData=sample rotation x i.val := by
  simp [datas,List.getD_map,i.isLt]

end EncodedCountingGlobalGraphBatch
