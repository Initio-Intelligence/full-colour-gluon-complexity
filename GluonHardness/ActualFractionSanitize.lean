import GluonHardness.ActualFractionMedian

namespace SourceCountingReduction.ActualFractionSanitize
open RationalInterpolationRuntime Turing.MultiTapeTM

def sanitize (a : Fraction) : Fraction := if a.2=0 then (0,1) else a

theorem valid (a : Fraction) : (sanitize a).2≠0 := by
  unfold sanitize
  split_ifs <;> simp_all

theorem unchanged (a : Fraction) (ha : a.2≠0) : sanitize a=a := by
  simp [sanitize,ha]

theorem preserves_accuracy (a : Fraction) (μ t : Real)
    (h : a.2≠0 ∧ |(value a : Real)-μ|≤t) :
    |(value (sanitize a) : Real)-μ|≤t := by
  rw [unchanged a h.1]
  exact h.2

@[fun_prop] theorem sanitize_polytime : ComputableInPolyTime sanitize fractionEncoding fractionEncoding := by
  unfold sanitize
  fun_prop

#print axioms valid
#print axioms unchanged
#print axioms preserves_accuracy
#print axioms sanitize_polytime
end SourceCountingReduction.ActualFractionSanitize
