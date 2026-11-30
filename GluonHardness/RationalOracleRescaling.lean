import GluonHardness.SeedMassExact
import GluonHardness.SeedOracleRecovery

/-! Exact rational implementation of the fixed physical normalization. Runtime
certification of this arithmetic is a separate obligation. -/
noncomputable section
namespace Color.RationalOracleRescaling

def rescale (n k : ℕ) (y : ℚ) : ℚ :=
  ((1/2 : ℚ)^k)^(n*(n+1))*y/7776

theorem rescale_correct (n k : ℕ) (y : ℚ) :
    ((rescale n k y : ℝ) : ℂ) = SeedOracleRecovery.rescaleAnswer n k (y : ℝ) := by
  simp [rescale, SeedOracleRecovery.rescaleAnswer, SeedMassExact.mass_eq]

#print axioms rescale_correct
end Color.RationalOracleRescaling
