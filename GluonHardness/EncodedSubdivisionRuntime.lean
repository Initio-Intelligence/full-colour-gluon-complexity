import GluonHardness.ParentCoordinateRuntime
import GluonHardness.EncodedSubdivision
import Complexity.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

/-! Actual multitape polynomial time for the literal subdivision compiler,
with all finite indices and path sizes encoded in unary. -/
namespace SourceCountingReduction.EncodedSubdivisionRuntime
open Turing.MultiTapeTM EncodedSubdivision
abbrev pairEncoding := encPair encUnary encUnary
abbrev natListEncoding := encList encUnary
abbrev edgeListEncoding := encList pairEncoding
abbrev inputEncoding := encPair encUnary (encPair edgeListEncoding (encPair natListEncoding natListEncoding))
abbrev outputEncoding := encPair encUnary (encPair edgeListEncoding natListEncoding)
set_option maxHeartbeats 2000000

@[fun_prop] theorem blocks_polytime : ComputableInPolyTime blocks natListEncoding edgeListEncoding := by
  unfold blocks
  fun_prop
@[fun_prop] theorem lengths_polytime : ComputableInPolyTime lengths natListEncoding natListEncoding := by
  unfold lengths
  fun_prop
@[fun_prop] theorem segmentIndex_polytime : ComputableInPolyTime
    (fun p : List Nat × Pair => segmentIndex p.1 p.2.1 p.2.2)
    (encPair natListEncoding pairEncoding) encUnary := by
  unfold segmentIndex
  fun_prop
@[fun_prop] theorem internalIndex_polytime : ComputableInPolyTime
    (fun p : Nat × (List Nat × Pair) => internalIndex p.1 p.2.1 p.2.2.1 p.2.2.2)
    (encPair encUnary (encPair natListEncoding pairEncoding)) encUnary := by
  unfold internalIndex
  fun_prop
@[fun_prop] theorem vertexCount_polytime : ComputableInPolyTime
    (fun p : Nat × List Nat => vertexCount p.1 p.2) (encPair encUnary natListEncoding) encUnary := by
  unfold vertexCount
  fun_prop
@[fun_prop] theorem endpoint_polytime : ComputableInPolyTime
    (fun p : (Nat × (List Pair × List Nat)) × Pair => endpoint p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2)
    (encPair (encPair encUnary (encPair edgeListEncoding natListEncoding)) pairEncoding) encUnary := by
  have hedge : ComputableInPolyTime
      (fun p : (Nat × (List Pair × List Nat)) × Pair => p.1.2.1[p.2.1]?.getD (0,0))
      (encPair (encPair encUnary (encPair edgeListEncoding natListEncoding)) pairEncoding) pairEncoding := by
    fun_prop
  have hleft := hedge.fst'
  have hright := hedge.snd'
  unfold endpoint
  fun_prop
@[fun_prop] theorem edgeList_polytime : ComputableInPolyTime
    (fun p : Nat × (List Pair × List Nat) => edgeList p.1 p.2.1 p.2.2)
    (encPair encUnary (encPair edgeListEncoding natListEncoding)) edgeListEncoding := by
  unfold edgeList
  apply ComputableInPolyTime.mapWithInput (encA := pairEncoding)
  · fun_prop
  · have hnext : ComputableInPolyTime
        (fun p : (Nat × (List Pair × List Nat)) × Pair => (p.1,(p.2.1,p.2.2+1)))
        (encPair (encPair encUnary (encPair edgeListEncoding natListEncoding)) pairEncoding)
        (encPair (encPair encUnary (encPair edgeListEncoding natListEncoding)) pairEncoding) := by fun_prop
    exact endpoint_polytime.prod (endpoint_polytime.comp hnext)
@[fun_prop] theorem embedOld_polytime : ComputableInPolyTime
    (fun p : List Nat × Nat => embedOld p.1 p.2) (encPair natListEncoding encUnary) encUnary := by
  unfold embedOld
  fun_prop
@[fun_prop] theorem rotationZero_polytime : ComputableInPolyTime
    (fun p : (List Nat × List Nat) × Pair => rotationZero p.1.1 p.1.2 p.2.1 p.2.2)
    (encPair (encPair natListEncoding natListEncoding) pairEncoding) encUnary := by
  unfold rotationZero
  fun_prop
@[fun_prop] theorem rotationOne_polytime : ComputableInPolyTime
    (fun p : (List Nat × List Nat) × Pair => rotationOne p.1.1 p.1.2 p.2.1 p.2.2)
    (encPair (encPair natListEncoding natListEncoding) pairEncoding) encUnary := by
  unfold rotationOne
  fun_prop
@[fun_prop] theorem rotationTable_polytime : ComputableInPolyTime
    (fun p : List Nat × List Nat => rotationTable p.1 p.2)
    (encPair natListEncoding natListEncoding) natListEncoding := by
  unfold rotationTable
  fun_prop

theorem compile_polytime : ComputableInPolyTime compile inputEncoding outputEncoding := by
  unfold compile
  fun_prop

#print axioms blocks_polytime
#print axioms rotationTable_polytime
#print axioms compile_polytime
end SourceCountingReduction.EncodedSubdivisionRuntime
