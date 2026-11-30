import GluonHardness.EncodedOrderedCNF
import GluonHardness.CNFIndependentRuntime

namespace SourceCountingReduction.CNFOrderedRuntime
open Turing.MultiTapeTM Cslib.Complexity CNFIndependentRuntime EncodedOrderedCNF
abbrev inputEncoding := encPair encCNF (encList encUnary)
abbrev outputEncoding := encPair encUnary (encPair graphEncoding encUnary)
abbrev tableInputEncoding := encPair occurrencesEncoding (encList encUnary)

@[fun_prop] theorem cycleEdge_polytime : ComputableInPolyTime
    (fun x : List Nat × Nat => cycleEdge x.1 x.2)
    (encPair (encList encUnary) encUnary) edgeEncoding := by unfold cycleEdge; fun_prop

@[fun_prop] theorem graph_polytime : ComputableInPolyTime
    (fun x : List EncodedCNFIndependent.Occurrence × List Nat => graph x.1 x.2)
    tableInputEncoding graphEncoding := by unfold graph; fun_prop

theorem compile_polytime : ComputableInPolyTime EncodedOrderedCNF.compile inputEncoding outputEncoding := by
  unfold EncodedOrderedCNF.compile
  fun_prop

#print axioms graph_polytime
#print axioms compile_polytime
end SourceCountingReduction.CNFOrderedRuntime
