import GluonHardness.HistogramCounting
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace Color

/-- Numerical resource bounds only; this file does not assert a machine-time bound. -/
theorem histogram_product_le (h : Histogram) :
    h.product ≤ 504 ^ h.total := by
  unfold Histogram.product
  calc
    _ ≤ 504 ^ h.h1 * 504 ^ h.h20 * 504 ^ h.h27 * 504 ^ h.hs * 504 ^ h.ha := by
      gcongr <;> norm_num
    _ = 504 ^ h.total := by simp [Histogram.total, pow_add]

theorem histogram_product_binary_bound (h : Histogram) :
    h.product ≤ 2 ^ (9 * h.total) := by
  calc
    h.product ≤ 504 ^ h.total := histogram_product_le h
    _ ≤ 512 ^ h.total := Nat.pow_le_pow_left (by decide) h.total
    _ = 2 ^ (9 * h.total) := by rw [pow_mul]; norm_num

theorem interpolation_entry_binary_bound (h : Histogram) (k : ℕ) :
    h.product ^ k < 2 ^ (9 * h.total * k + 1) := by
  have hle : h.product ^ k ≤ 2 ^ (9 * h.total * k) := by
    calc
      h.product ^ k ≤ (2 ^ (9 * h.total)) ^ k := Nat.pow_le_pow_left (histogram_product_binary_bound h) k
      _ = _ := (pow_mul _ _ _).symm
  have hp : 0 < 2 ^ (9 * h.total * k) := by positivity
  rw [pow_succ]
  omega

theorem gadget_vertex_count_bound (m k : ℕ) (hk : k ≤ (m + 1)^4) :
    6 * m * k ≤ 6 * m * (m + 1)^4 := Nat.mul_le_mul_left _ hk

#print axioms histogram_product_le
#print axioms interpolation_entry_binary_bound
#print axioms gadget_vertex_count_bound
end Color
