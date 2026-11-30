import GluonHardness.EncodedCNFIndependent
import GluonHardness.GadgetTableRuntime

namespace SourceCountingReduction.CNFIndependentRuntime
open Turing.MultiTapeTM Cslib.Complexity Cslib.Logic.PL EncodedCNFIndependent
abbrev literalEncoding := encPair encNat encBool
abbrev occurrenceEncoding := encPair encUnary literalEncoding
abbrev occurrencesEncoding := encList occurrenceEncoding
abbrev edgeEncoding := encPair encUnary encUnary
abbrev graphEncoding := encList edgeEncoding
abbrev indexedEncoding := encPair occurrencesEncoding encUnary
set_option maxHeartbeats 200000

@[fun_prop] theorem occurrences_polytime : ComputableInPolyTime EncodedCNFIndependent.occurrences encCNF occurrencesEncoding := by
  unfold EncodedCNFIndependent.occurrences
  apply ComputableInPolyTime.of_tidy
  apply ComputableTidilyInPolyTime.flatMapWithInput (encA := encUnary)
  · exact (show ComputableInPolyTime (fun φ : CNF Nat => List.range φ.length)
      encCNF (encList encUnary) by fun_prop).tidy
  · apply ComputableInPolyTime.tidy
    apply ComputableInPolyTime.mapWithInput (encA := literalEncoding)
    · exact show ComputableInPolyTime (fun x : CNF Nat × Nat => x.1.getD x.2 [])
        (encPair encCNF encUnary) (encList literalEncoding) by fun_prop
    · exact show ComputableInPolyTime (fun x : (CNF Nat × Nat) × Literal Nat => (x.1.2,x.2))
        (encPair (encPair encCNF encUnary) literalEncoding) occurrenceEncoding by fun_prop
@[fun_prop] theorem block_polytime : ComputableInPolyTime
    (fun x : List Occurrence × Nat => block x.1 x.2)
    (encPair occurrencesEncoding encNat) (encList encUnary) := by
  unfold block
  fun_prop
@[fun_prop] theorem nextOccurrence_polytime : ComputableInPolyTime
    (fun x : List Occurrence × Nat => nextOccurrence x.1 x.2) indexedEncoding encUnary := by
  unfold nextOccurrence
  fun_prop
@[fun_prop] theorem pairEdge_polytime : ComputableInPolyTime pairEdge encUnary edgeEncoding := by
  unfold pairEdge
  fun_prop
@[fun_prop] theorem cycleEdge_polytime : ComputableInPolyTime
    (fun x : List Occurrence × Nat => cycleEdge x.1 x.2) indexedEncoding edgeEncoding := by
  unfold cycleEdge
  fun_prop
@[fun_prop] theorem literalEdge_polytime : ComputableInPolyTime
    (fun x : List Occurrence × Nat => literalEdge x.1 x.2) indexedEncoding edgeEncoding := by
  unfold literalEdge
  fun_prop
@[fun_prop] theorem clauseEdges_polytime : ComputableInPolyTime
    (fun x : List Occurrence × Nat => clauseEdges x.1 x.2) indexedEncoding graphEncoding := by
  unfold clauseEdges
  fun_prop
@[fun_prop] theorem graph_polytime : ComputableInPolyTime graph occurrencesEncoding graphEncoding := by
  unfold graph
  fun_prop
@[fun_prop] theorem compile_polytime : ComputableInPolyTime EncodedCNFIndependent.compile encCNF graphEncoding := by
  have h := graph_polytime.comp occurrences_polytime
  exact h
@[fun_prop] theorem threshold_polytime : ComputableInPolyTime threshold encCNF encUnary := by
  unfold threshold
  fun_prop
#print axioms occurrences_polytime
#print axioms nextOccurrence_polytime
#print axioms compile_polytime
#print axioms threshold_polytime
end SourceCountingReduction.CNFIndependentRuntime
