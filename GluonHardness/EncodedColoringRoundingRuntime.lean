import GluonHardness.EncodedColoringRounding
import GluonHardness.GaussianRecoveryRuntime
import Complexity.Computability.PolyTime.Int.ExactDiv

namespace SourceCountingReduction.EncodedColoringRoundingRuntime
open Turing.MultiTapeTM EncodedColoringRounding RationalInterpolationRuntime
abbrev inputEncoding := encPair (encPair encUnary encUnary) fractionEncoding

@[fun_prop] theorem powerEight_polytime : ComputableInPolyTime powerEight encUnary encIntBin := by
  unfold powerEight
  fun_prop

@[fun_prop] theorem positiveDenominator_polytime : ComputableInPolyTime positiveDenominator
    fractionEncoding fractionEncoding := by
  unfold positiveDenominator
  fun_prop

@[fun_prop] theorem rounded_polytime : ComputableInPolyTime
    (fun p : Nat × Fraction => rounded p.1 p.2) (encPair encUnary fractionEncoding) encIntBin := by
  unfold rounded
  fun_prop

theorem finalCount_polytime : ComputableInPolyTime
    (fun p : (Nat × Nat) × Fraction => finalCount p.1.1 p.1.2 p.2) inputEncoding encIntBin := by
  unfold finalCount
  fun_prop

#print axioms powerEight_polytime
#print axioms positiveDenominator_polytime
#print axioms rounded_polytime
#print axioms finalCount_polytime
end SourceCountingReduction.EncodedColoringRoundingRuntime
