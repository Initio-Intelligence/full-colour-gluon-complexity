import GluonHardness.EncodedCubicIncidence
import GluonHardness.CNFIndependentRuntime
import GluonHardness.EncodedCoalitionRuntime

namespace SourceCountingReduction.EncodedCubicIncidenceRuntime
open Turing.MultiTapeTM Cslib.Complexity CNFIndependentRuntime EncodedCubicIncidence
abbrev inputEncoding := encPair encUnary (encPair graphEncoding (encList encUnary))
set_option maxHeartbeats 1000000

@[fun_prop] theorem label_polytime : ComputableInPolyTime
    (fun x : List EncodedCNFIndependent.Edge × Nat => label x.1 x.2)
    (encPair graphEncoding encUnary) encUnary := by unfold label; fun_prop

@[fun_prop] theorem labels_polytime : ComputableInPolyTime labels graphEncoding (encList encUnary) := by
  unfold labels
  fun_prop

@[fun_prop] theorem representative_polytime : ComputableInPolyTime
    (fun x : List EncodedCNFIndependent.Edge × Nat => representative x.1 x.2)
    (encPair graphEncoding encUnary) encUnary := by unfold representative; fun_prop

@[fun_prop] theorem port_polytime : ComputableInPolyTime
    (fun x : (List EncodedCNFIndependent.Edge × List Nat) × Nat => port x.1.1 x.1.2 x.2)
    (encPair (encPair graphEncoding (encList encUnary)) encUnary) encUnary := by
  unfold port
  fun_prop

theorem compile_polytime : ComputableInPolyTime EncodedCubicIncidence.compile inputEncoding EncodedCoalitionRuntime.inputEncoding := by
  have hm : ComputableInPolyTime
      (fun x : Input => (List.range (x.2.1.length*2)).map
        (fun d => (label x.2.1 d,port x.2.1 x.2.2 d)))
      inputEncoding (encList EncodedCoalitionRuntime.pairEncoding) := by
    apply ComputableInPolyTime.mapWithInput (encA:=encUnary)
    · fun_prop
    · exact (label_polytime.comp (show ComputableInPolyTime
        (fun x : Input × Nat => (x.1.2.1,x.2)) (encPair inputEncoding encUnary)
        (encPair graphEncoding encUnary) by fun_prop)).pair
        (port_polytime.comp (show ComputableInPolyTime
          (fun x : Input × Nat => (x.1.2,x.2)) (encPair inputEncoding encUnary)
          (encPair (encPair graphEncoding (encList encUnary)) encUnary) by fun_prop))
  unfold EncodedCubicIncidence.compile
  exact (show ComputableInPolyTime (fun x : Input => (x.1,x.2.1.length))
    inputEncoding EncodedCoalitionRuntime.pairEncoding by fun_prop).pair hm

#print axioms compile_polytime
end SourceCountingReduction.EncodedCubicIncidenceRuntime
