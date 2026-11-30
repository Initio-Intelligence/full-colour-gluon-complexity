import GluonHardness.EncodedPhysicalQuery
import GluonHardness.ParentCoordinateRuntime
import GluonHardness.SharedPhysicalQueryRuntime

/-! Polynomial runtime for the explicit grid-to-physical-query arithmetic. -/
namespace SourceCountingReduction.EncodedPhysicalQueryRuntime
open Turing.MultiTapeTM EncodedPhysicalQuery
open ParentCoordinateRuntime SharedPhysicalQueryRuntime
set_option maxHeartbeats 2000000

abbrev gridEncoding := encPair (encPair parentEncoding parentEncoding)
  (encPair encUnary (encPair encIntBin encIntBin))
abbrev inputEncoding := encPair gridEncoding (encPair encUnary encUnary)

@[fun_prop] theorem directionNumerator_polytime : ComputableInPolyTime directionNumerator
    gaussianEncoding vecEncoding := by
  unfold directionNumerator
  fun_prop

@[fun_prop] theorem directionList_polytime : ComputableInPolyTime
    (fun x : (List Nat × List Nat) × (Nat × (Int × Int)) =>
      directionList x.1.1 x.1.2 x.2.1 x.2.2.1 x.2.2.2)
    gridEncoding (encList vecEncoding) := by
  unfold directionList
  apply ComputableInPolyTime.of_tidy
  apply ComputableTidilyInPolyTime.mapWithInput (encA := encUnary)
  · fun_prop
  · apply ComputableInPolyTime.tidy
    have hinput : ComputableInPolyTime
        (fun p : ((List Nat × List Nat) × (Nat × (Int × Int))) × Nat =>
          (((p.1.1.1,p.1.1.2),(4+p.2,p.1.2.2.1)),p.1.2.2.2))
        (encPair gridEncoding encUnary) innerEncoding := by fun_prop
    simpa only [Function.comp_def] using
      directionNumerator_polytime.comp (sliceCoordinate_polytime.comp hinput)

attribute [local fun_prop] SharedPhysicalQueryRuntime.compile_polytime

theorem compile_polytime : ComputableInPolyTime EncodedPhysicalQuery.compile inputEncoding queryEncoding := by
  unfold EncodedPhysicalQuery.compile
  have hd := directionList_polytime.comp
    (show ComputableInPolyTime (fun x : EncodedPhysicalQuery.Input => x.1) inputEncoding gridEncoding by fun_prop)
  have hk : ComputableInPolyTime (fun x : EncodedPhysicalQuery.Input => x.2.1)
      inputEncoding encUnary := by fun_prop
  have hp : ComputableInPolyTime (fun x : EncodedPhysicalQuery.Input => x.2.2)
      inputEncoding encUnary := by fun_prop
  simpa only [Function.comp_def] using
    SharedPhysicalQueryRuntime.compile_polytime.comp ((hk.prod hd).prod hp)

#print axioms directionNumerator_polytime
#print axioms directionList_polytime
#print axioms compile_polytime
end SourceCountingReduction.EncodedPhysicalQueryRuntime
