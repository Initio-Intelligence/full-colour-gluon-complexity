import GluonHardness.EncodedISRegularizer
import GluonHardness.CNFIndependentRuntime

set_option maxHeartbeats 1000000
namespace SourceCountingReduction.ISRegularizerRuntime
open Turing.MultiTapeTM Cslib.Complexity CNFIndependentRuntime EncodedISRegularizer
abbrev inputEncoding := encPair encUnary (encPair graphEncoding encUnary)
abbrev graphInputEncoding := encPair encUnary graphEncoding

@[fun_prop] theorem edgeDegree_polytime : ComputableInPolyTime
    (fun x : List EncodedCNFIndependent.Edge × Nat => edgeDegree x.1 x.2)
    (encPair graphEncoding encUnary) encUnary := by unfold edgeDegree; fun_prop

@[fun_prop] theorem deficits_polytime : ComputableInPolyTime
    (fun x : Nat × List EncodedCNFIndependent.Edge => deficits x.1 x.2)
    graphInputEncoding (encList encUnary) := by unfold deficits; fun_prop

@[fun_prop] theorem gadgetEdges_polytime : ComputableInPolyTime
    (fun x : (Nat × Nat) × Nat => gadgetEdges x.1.1 x.1.2 x.2)
    (encPair (encPair encUnary encUnary) encUnary) graphEncoding := by
  unfold gadgetEdges
  fun_prop

attribute [local irreducible] edgeDegree deficits gadgetEdges

@[fun_prop] theorem graph_polytime : ComputableInPolyTime
    (fun x : Nat × List EncodedCNFIndependent.Edge => graph x.1 x.2)
    graphInputEncoding graphEncoding := by
  have hf : ComputableInPolyTime
      (fun x : Nat × List EncodedCNFIndependent.Edge =>
        (List.range (deficits x.1 x.2).length).flatMap
          (fun d => gadgetEdges x.1 ((deficits x.1 x.2).getD d 0) d))
      graphInputEncoding graphEncoding := by
    apply ComputableInPolyTime.of_tidy
    apply ComputableTidilyInPolyTime.flatMapWithInput (encA:=encUnary)
    · exact (show ComputableInPolyTime
        (fun x : Nat × List EncodedCNFIndependent.Edge => List.range (deficits x.1 x.2).length)
        graphInputEncoding (encList encUnary) by fun_prop).tidy
    · apply ComputableInPolyTime.tidy
      exact gadgetEdges_polytime.comp (show ComputableInPolyTime
        (fun x : (Nat × List EncodedCNFIndependent.Edge) × Nat =>
          ((x.1.1,(deficits x.1.1 x.1.2).getD x.2 0),x.2))
        (encPair graphInputEncoding encUnary) (encPair (encPair encUnary encUnary) encUnary) by fun_prop)
  unfold graph
  fun_prop

attribute [local irreducible] graph

theorem compile_polytime : ComputableInPolyTime EncodedISRegularizer.compile inputEncoding inputEncoding := by
  unfold EncodedISRegularizer.compile
  fun_prop

#print axioms edgeDegree_polytime
#print axioms deficits_polytime
#print axioms graph_polytime
#print axioms compile_polytime
end SourceCountingReduction.ISRegularizerRuntime
