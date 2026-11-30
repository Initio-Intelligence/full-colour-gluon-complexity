import GluonHardness.SeedScheduleRuntime
import GluonHardness.EncodedPhysicalQueryRuntime
import GluonHardness.EncodedQueryFamily

namespace SourceCountingReduction.QueryFamilyRuntime
open Turing.MultiTapeTM EncodedQueryFamily
open ParentCoordinateRuntime SharedPhysicalQueryRuntime
abbrev gridEncoding := encPair nodeEncoding (encPair encUnary encUnary)
abbrev inputEncoding := encPair SeedScheduleRuntime.inputEncoding (encPair encUnary encUnary)
attribute [local fun_prop] outerNodes_polytime innerNodes_polytime
attribute [local fun_prop] EncodedPhysicalQueryRuntime.compile_polytime
attribute [local fun_prop] SeedScheduleRuntime.parentArrays_polytime
set_option maxHeartbeats 2000000

@[fun_prop] theorem row_polytime : ComputableInPolyTime
    (fun x : GridInput × Nat => row x.1 x.2)
    (encPair gridEncoding encUnary) (encList queryEncoding) := by
  unfold row
  apply ComputableInPolyTime.of_tidy
  apply ComputableTidilyInPolyTime.mapWithInput (encA := encUnary)
  · apply ComputableInPolyTime.tidy
    exact innerNodes_polytime.comp (show ComputableInPolyTime
      (fun x : GridInput × Nat => (x.1.1.1,(x.1.1.2,(x.2 : Int))))
      (encPair gridEncoding encUnary) legalityEncoding by fun_prop)
  · apply ComputableInPolyTime.tidy
    exact EncodedPhysicalQueryRuntime.compile_polytime.comp (show ComputableInPolyTime
      (fun x : (GridInput × Nat) × Nat =>
        ((x.1.1.1.1,(x.1.1.1.2,((x.1.2 : Int),(x.2 : Int)))),x.1.1.2))
      (encPair (encPair gridEncoding encUnary) encUnary)
      EncodedPhysicalQueryRuntime.inputEncoding by fun_prop)

@[fun_prop] theorem grid_polytime : ComputableInPolyTime grid gridEncoding
    (encList (encList queryEncoding)) := by
  unfold grid
  apply ComputableInPolyTime.of_tidy
  apply ComputableTidilyInPolyTime.mapWithInput (encA := encUnary)
  · exact (outerNodes_polytime.comp (show ComputableInPolyTime
      (fun x : GridInput => x.1) gridEncoding nodeEncoding by fun_prop)).tidy
  · exact row_polytime.tidy

@[fun_prop] theorem prepare_polytime : ComputableInPolyTime prepare inputEncoding gridEncoding := by
  unfold prepare
  have h := SeedScheduleRuntime.parentArrays_polytime.comp
    (show ComputableInPolyTime (fun x : Input => x.1) inputEncoding SeedScheduleRuntime.inputEncoding by fun_prop)
  fun_prop

theorem compile_polytime : ComputableInPolyTime compile inputEncoding
    (encList (encList queryEncoding)) := grid_polytime.comp prepare_polytime

#print axioms row_polytime
#print axioms grid_polytime
#print axioms prepare_polytime
#print axioms compile_polytime
end SourceCountingReduction.QueryFamilyRuntime
