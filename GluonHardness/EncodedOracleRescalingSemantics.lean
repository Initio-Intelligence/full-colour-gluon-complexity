import GluonHardness.EncodedOracleRescaling
import GluonHardness.RationalOracleRescaling

namespace Color.EncodedOracleRescalingSemantics

theorem rescale_correct (n k : Nat) (y : Int × Int) :
    (((((EncodedOracleRescaling.rescale n k y).1 : Rat)/
      (EncodedOracleRescaling.rescale n k y).2 : Rat) : Real) : Complex)=
      SeedOracleRecovery.rescaleAnswer n k (((y.1 : Rat)/y.2 : Rat) : Real) := by
  rw [EncodedOracleRescaling.value]
  exact RationalOracleRescaling.rescale_correct n k _

#print axioms rescale_correct
end Color.EncodedOracleRescalingSemantics
