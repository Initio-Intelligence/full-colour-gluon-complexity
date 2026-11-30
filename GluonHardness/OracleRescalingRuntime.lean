import GluonHardness.GaussianRecoveryRuntime
import GluonHardness.EncodedOracleRescaling

namespace SourceCountingReduction.OracleRescalingRuntime
open Turing.MultiTapeTM RationalInterpolationRuntime
abbrev inputEncoding := encPair (encPair encUnary encUnary) fractionEncoding

theorem rescale_polytime : ComputableInPolyTime
    (fun x : (Nat × Nat) × Fraction => EncodedOracleRescaling.rescale x.1.1 x.1.2 x.2)
    inputEncoding fractionEncoding := by
  unfold EncodedOracleRescaling.rescale
  fun_prop

#print axioms rescale_polytime
end SourceCountingReduction.OracleRescalingRuntime
