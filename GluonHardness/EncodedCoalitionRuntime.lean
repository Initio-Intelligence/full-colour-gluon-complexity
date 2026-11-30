import GluonHardness.EncodedSubdivisionRuntime
import GluonHardness.EncodedCoalition
namespace SourceCountingReduction.EncodedCoalitionRuntime
open Turing.MultiTapeTM EncodedCoalition
abbrev pairEncoding := encPair encUnary encUnary
abbrev edgeEncoding := encPair pairEncoding encUnary
abbrev edgeListEncoding := encList edgeEncoding
abbrev natListEncoding := encList encUnary
abbrev inputEncoding := encPair pairEncoding (encList pairEncoding)
abbrev outputEncoding := encPair encUnary (encPair (encList pairEncoding) (encPair natListEncoding natListEncoding))
set_option maxHeartbeats 200000

@[fun_prop] theorem piece_polytime : ComputableInPolyTime (fun p : List Nat × List Edge => piece p.1 p.2) (encPair natListEncoding edgeListEncoding) edgeListEncoding := by
  unfold piece
  fun_prop

@[fun_prop] theorem wheel_polytime : ComputableInPolyTime wheel encUnary edgeListEncoding := by
  have h1 : ComputableInPolyTime (fun v : Nat =>
      (List.range 6).map (fun i => ((v*7,v*7+i+1),0))) encUnary edgeListEncoding := by
    apply ComputableInPolyTime.mapWithInput (encA := encUnary)
    · fun_prop
    · fun_prop
  have h2 : ComputableInPolyTime (fun v : Nat =>
      (List.range 6).map (fun i => ((v*7+i+1,v*7+(i+1)%6+1),2))) encUnary edgeListEncoding := by
    apply ComputableInPolyTime.mapWithInput (encA := encUnary)
    · fun_prop
    · fun_prop
  unfold wheel
  apply ComputableInPolyTime.listAppend'
  · exact ComputableInPolyTime.listAppend' h1 h2
  · fun_prop

@[fun_prop] theorem corner_polytime : ComputableInPolyTime corner encUnary encUnary := by
  unfold corner
  fun_prop

@[fun_prop] theorem edgeNodes_polytime : ComputableInPolyTime (fun p : Input × Nat => edgeNodes p.1 p.2) (encPair inputEncoding encUnary) natListEncoding := by
  unfold edgeNodes
  fun_prop

@[fun_prop] theorem edges_polytime : ComputableInPolyTime edges inputEncoding edgeListEncoding := by
  unfold edges
  apply ComputableInPolyTime.listAppend' <;> fun_prop

@[fun_prop] theorem wheelCode_polytime : ComputableInPolyTime wheelCode encUnary encUnary := by
  unfold wheelCode
  fun_prop

@[fun_prop] theorem frontCode_polytime : ComputableInPolyTime frontCode encUnary encUnary := by
  unfold frontCode
  fun_prop

@[fun_prop] theorem backCode_polytime : ComputableInPolyTime backCode encUnary encUnary := by
  unfold backCode
  fun_prop

@[fun_prop] theorem baseRotation_polytime : ComputableInPolyTime (fun p : Nat × Nat => baseRotation p.1 p.2) pairEncoding encUnary := by
  unfold baseRotation
  fun_prop

@[fun_prop] theorem spliceWheel_polytime : ComputableInPolyTime (fun p : Input × Pair => spliceWheel p.1 p.2.1 p.2.2) (encPair inputEncoding pairEncoding) encUnary := by
  unfold spliceWheel
  fun_prop

@[fun_prop] theorem spliceFront_polytime : ComputableInPolyTime (fun p : Input × Pair => spliceFront p.1 p.2.1 p.2.2) (encPair inputEncoding pairEncoding) encUnary := by
  unfold spliceFront
  fun_prop

@[fun_prop] theorem spliceBack_polytime : ComputableInPolyTime (fun p : Input × Pair => spliceBack p.1 p.2.1 p.2.2) (encPair inputEncoding pairEncoding) encUnary := by
  unfold spliceBack
  fun_prop

@[fun_prop] theorem splice_polytime : ComputableInPolyTime (fun p : Input × Nat => splice p.1 p.2) (encPair inputEncoding encUnary) encUnary := by
  unfold splice
  fun_prop

@[fun_prop] theorem rotationTable_polytime : ComputableInPolyTime rotationTable inputEncoding natListEncoding := by
  unfold rotationTable
  fun_prop

@[fun_prop] theorem compile_polytime : ComputableInPolyTime compile inputEncoding outputEncoding := by
  unfold compile
  fun_prop

#print axioms compile_polytime
end SourceCountingReduction.EncodedCoalitionRuntime
