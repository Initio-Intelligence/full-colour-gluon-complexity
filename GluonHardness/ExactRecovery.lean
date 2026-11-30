import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace Color

/-- Nearest-integer recovery at strict half-unit error, with an explicit floor algorithm. -/
theorem rounded_eq_of_error_lt_half (x : ℚ) (k : ℤ)
    (h : |x - (k : ℚ)| < 1 / 2) : Int.floor (x + 1 / 2) = k := by
  apply Int.floor_eq_iff.mpr
  rcases abs_lt.mp h with ⟨hl, hu⟩
  constructor <;> linarith

/-- A denominator bound becomes a concrete, exact recovery algorithm.
This theorem does not assume a nonzero target and handles signed values. -/
theorem recover_scaled_integer (v : ℕ) (x : ℚ) (k : ℤ)
    (h : |x - (k : ℚ) / (2 : ℚ)^v| < 1 / (2 : ℚ)^(v+1)) :
    Int.floor ((2 : ℚ)^v * x + 1/2) = k := by
  apply rounded_eq_of_error_lt_half
  have hp : (0 : ℚ) < 2^v := by positivity
  have hn : (2 : ℚ)^v ≠ 0 := ne_of_gt hp
  have heq : (2 : ℚ)^v * x - (k : ℚ) =
      (2 : ℚ)^v * (x - (k : ℚ) / (2 : ℚ)^v) := by
    field_simp
  rw [heq, abs_mul, abs_of_pos hp]
  have hm := mul_lt_mul_of_pos_left h hp
  have hr : (2 : ℚ)^v * (1 / (2 : ℚ)^(v+1)) = 1/2 := by
    rw [pow_succ]
    field_simp
  rwa [hr] at hm

#print axioms rounded_eq_of_error_lt_half
#print axioms recover_scaled_integer
end Color
