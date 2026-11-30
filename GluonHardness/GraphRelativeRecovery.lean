import GluonHardness.GraphBounds
import GluonHardness.ExactRecovery

/-! Relative precision for both graph oracles, including zero and signed outputs.
The integer recovered from a squared query is the square of the scaled graph
integer. This rounding step requires no choice of the sign of a graph value. -/

namespace ClosedColorGraph

/-- Rounding a rational response on a dyadic lattice is executable. -/
def roundReply (scale : ℕ) (x : ℚ) : ℤ :=
  ⌊(2 : ℚ)^scale * x + 1/2⌋

private theorem roundReply_eq {scale bits : ℕ} {k : ℤ} {x : ℚ}
    (bound : |k| ≤ (2 : ℤ)^bits)
    (error : |(x : ℝ) - (k : ℝ) / 2^scale| ≤
      |(k : ℝ) / 2^scale| / 2^(bits+2)) : roundReply scale x = k := by
  have hk : |(k : ℝ)| ≤ (2 : ℝ)^bits := by exact_mod_cast bound
  have hs : 0 < (2 : ℝ)^scale := by positivity
  have hb : 0 < (2 : ℝ)^bits := by positivity
  rw [abs_div, abs_of_pos hs, pow_add] at error
  have he : |(x : ℝ) - (k : ℝ) / 2^scale| < 1 / 2^(scale+1) := by
    apply lt_of_le_of_lt error
    rw [pow_succ (2 : ℝ) scale]
    calc
      _ ≤ (2 : ℝ)^bits / 2^scale / (2^bits * 2^2) := by gcongr
      _ < _ := by field_simp; nlinarith
  apply Color.recover_scaled_integer
  have hcast : ((|(x - (k : ℚ) / 2^scale)| : ℚ) : ℝ) <
      ((1 / (2 : ℚ)^(scale+1) : ℚ) : ℝ) := by push_cast; exact he
  exact Rat.cast_lt.mp hcast

theorem round_signed_reply {v e : ℕ} (g : CubicGraph v e) (x : ℚ)
    (error : |(x : ℝ) - fEvaluation g| ≤ |fEvaluation g| / 2^(6*v+2)) :
    roundReply v x = integerEvaluation g := by
  rw [fEvaluation_eq_scaled_integer] at error
  exact roundReply_eq (integerEvaluation_binary_bound g) error

theorem round_squared_reply {v e : ℕ} (g : CubicGraph v e) (x : ℚ)
    (error : |(x : ℝ) - fEvaluation g ^ 2| ≤ |fEvaluation g ^ 2| / 2^(12*v+2)) :
    roundReply (2*v) x = integerEvaluation g ^ 2 := by
  have bound : |integerEvaluation g ^ 2| ≤ (2 : ℤ)^(12*v) := by
    rw [abs_pow, show 12*v = (6*v)*2 by omega, pow_mul]
    gcongr
    exact integerEvaluation_binary_bound g
  apply roundReply_eq bound
  rw [fEvaluation_eq_scaled_integer, div_pow] at error
  simpa only [Int.cast_pow, show 2*v = v*2 by omega, pow_mul] using error

#print axioms round_signed_reply
#print axioms round_squared_reply

end ClosedColorGraph
