import GluonHardness.ParentCoordinateRuntime
import GluonHardness.EncodedSeedSchedule

/-! Actual polynomial-time construction of finite retained parent arrays. -/
namespace SourceCountingReduction.SeedScheduleRuntime
open Turing.MultiTapeTM EncodedSeedSchedule
abbrev pairEncoding := encPair encUnary encUnary
abbrev inputEncoding := encPair pairEncoding (encList pairEncoding)

@[fun_prop] theorem passPairs_polytime : ComputableInPolyTime passPairs encUnary (encList pairEncoding) := by
  unfold passPairs
  fun_prop

@[fun_prop] theorem mixingPairs_polytime : ComputableInPolyTime
    (fun p : ℕ × ℕ => mixingPairs p.1 p.2) pairEncoding (encList pairEncoding) := by
  unfold mixingPairs
  fun_prop

@[fun_prop] theorem schedulePairs_polytime : ComputableInPolyTime
    (fun p : (ℕ × ℕ) × List (ℕ × ℕ) => schedulePairs p.1.1 p.1.2 p.2)
    inputEncoding (encList pairEncoding) := by
  unfold schedulePairs
  fun_prop

theorem parentArrays_polytime : ComputableInPolyTime
    (fun p : (ℕ × ℕ) × List (ℕ × ℕ) => (parentZ p.1.1 p.1.2 p.2,parentW p.1.1 p.1.2 p.2))
    inputEncoding (encPair (encList encUnary) (encList encUnary)) := by
  unfold parentZ parentW
  fun_prop

#print axioms schedulePairs_polytime
#print axioms parentArrays_polytime
end SourceCountingReduction.SeedScheduleRuntime
