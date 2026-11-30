import GluonHardness.CurrentInterpolationError

/-! Explicit polynomial guard bits for the scalar current interpolation stage. -/
namespace Color.CurrentPrecision

def guard (n N b : ℕ) : ℕ := n+N+b+(N+2)*N

theorem amplification_bound (n N b : ℕ) :
    2^n*N*2^b*(1+2*N)^N ≤ 2^(guard n N b) := by
  have hN : N ≤ 2^N := Nat.le_of_lt (Nat.lt_two_pow_self (n := N))
  have hbase : 1+2*N ≤ 2^(N+2) := by
    rw [pow_add]
    have hp : 0 < 2^N := by positivity
    norm_num
    nlinarith
  calc
    _ ≤ 2^n*2^N*2^b*(2^(N+2))^N := by gcongr
    _ = _ := by rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]; rfl

theorem error_le_dyadic (n N b L k : ℕ) (hk : L+guard n N b ≤ k) :
    (2 : ℝ)^n*N*(2 : ℝ)^b*(1+2*(N : ℝ))^N*(1/2 : ℝ)^k ≤ (1/2 : ℝ)^L := by
  have ha : (2 : ℝ)^n*N*(2 : ℝ)^b*(1+2*(N : ℝ))^N ≤ (2 : ℝ)^(guard n N b) := by
    exact_mod_cast amplification_bound n N b
  have hp : (1/2 : ℝ)^k ≤ (1/2 : ℝ)^(L+guard n N b) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
  calc
    _ ≤ (2 : ℝ)^(guard n N b)*(1/2 : ℝ)^(L+guard n N b) :=
      mul_le_mul ha hp (by positivity) (by positivity)
    _ = _ := by
      rw [pow_add]
      calc
        _ = (1/2 : ℝ)^L*(2*(1/2 : ℝ))^(guard n N b) := by rw [mul_pow]; ring
        _ = _ := by norm_num

#print axioms amplification_bound
#print axioms error_le_dyadic
end Color.CurrentPrecision
