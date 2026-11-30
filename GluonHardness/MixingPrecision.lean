import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Basic.Real.Basic

namespace Color

/-- Conservative precision overhead for an m-letter dipole word on r retained colors. -/
def mixingGuard (r m : ℕ) : ℕ := (6*r+4)*m + 16*r + 2

theorem mixing_amplification_bound (r m : ℕ) :
    8^(2*r) * (16*8^(2*r))^m * (4*r*320^r) ≤ 2^(mixingGuard r m) := by
  have hr : r ≤ 2^r := Nat.le_of_lt (Nat.lt_two_pow_self (n := r))
  have h320 : 320^r ≤ 2^(9*r) := by
    calc
      320^r ≤ 512^r := Nat.pow_le_pow_left (by decide) r
      _ = _ := by rw [pow_mul]; norm_num
  have hsmall : 4*r*320^r ≤ 2^(2+10*r) := by
    calc
      _ ≤ 4*2^r*2^(9*r) := by gcongr
      _ = _ := by
        change 2^2*2^r*2^(9*r) = _
        rw [← pow_add, ← pow_add]
        congr 1
        ring
  have hlarge : 8^(2*r) * (16*8^(2*r))^m = 2^(6*r+(4+6*r)*m) := by
    have h8 : 8^(2*r) = 2^(6*r) := by
      change (2^3)^(2*r) = _
      rw [← pow_mul]
      congr 1
      ring
    rw [h8]
    change 2^(6*r) * (2^4*2^(6*r))^m = _
    rw [← pow_add, ← pow_mul, ← pow_add]
  calc
    _ ≤ (8^(2*r) * (16*8^(2*r))^m) * 2^(2+10*r) :=
      Nat.mul_le_mul_left _ hsmall
    _ = _ := by
      rw [hlarge, ← pow_add]
      unfold mixingGuard
      congr 1
      ring

/-- The explicit polynomial guard turns the conservative correlated mixing
and word-entry bounds into any requested dyadic absolute accuracy. -/
theorem mixing_error_le_dyadic (r m L k : ℕ) (hk : L + mixingGuard r m ≤ k) :
    (8 : ℝ)^(2*r) * (16*8^(2*r))^m *
      (4*(r : ℝ)*320^r*(1/2 : ℝ)^k) ≤ (1/2 : ℝ)^L := by
  have ha : (8 : ℝ)^(2*r) * (16*8^(2*r))^m * (4*(r : ℝ)*320^r) ≤
      (2 : ℝ)^(mixingGuard r m) := by
    exact_mod_cast mixing_amplification_bound r m
  have hp : (1/2 : ℝ)^k ≤ (1/2 : ℝ)^(L+mixingGuard r m) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
  calc
    _ = ((8 : ℝ)^(2*r) * (16*8^(2*r))^m * (4*(r : ℝ)*320^r)) *
        (1/2 : ℝ)^k := by ring
    _ ≤ (2 : ℝ)^(mixingGuard r m) * (1/2 : ℝ)^(L+mixingGuard r m) :=
      mul_le_mul ha hp (by positivity) (by positivity)
    _ = _ := by
      rw [pow_add]
      calc
        _ = (1/2 : ℝ)^L * (2*(1/2 : ℝ))^(mixingGuard r m) := by
          rw [mul_pow]
          ring
        _ = _ := by norm_num

#print axioms mixing_amplification_bound
#print axioms mixing_error_le_dyadic
end Color
