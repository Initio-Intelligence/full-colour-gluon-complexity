import GluonHardness.GeometricLeadingCoefficient
import Mathlib.Data.Nat.Log

namespace GeometricHamiltonian.Labels

def labelBits (m : ℕ) := m.log2+1
def exponent (m : ℕ) := 5 + 2*m + labelBits m*(3*m+1)
def step (m : ℕ) : ℚ := ((2:ℚ)^exponent m)⁻¹

theorem label_fits (m : ℕ) : m ≤ 2^labelBits m := by
  simpa [labelBits,Nat.log2_eq_log_two] using (Nat.lt_pow_succ_log_self (b:=2) (by decide) m).le

theorem denominator_size (m : ℕ) :
    32*m.factorial*4^m*(m^2)^m ≤ 2^exponent m := by
  let R := 2^labelBits m
  have h : m≤R := label_fits m
  have h₁ : m.factorial≤R^m := m.factorial_le_pow.trans (Nat.pow_le_pow_left h m)
  have h₂ : (m^2)^m≤(R^2)^m := Nat.pow_le_pow_left (Nat.pow_le_pow_left h 2) m
  calc
    _ ≤ 32*R^m*4^m*(R^2)^m := by gcongr
    _ = 2^(5+2*m+labelBits m*(3*m)) := by
      rw [show (4:ℕ)=2^2 by decide,show (32:ℕ)=2^5 by decide]
      simp only [R,←pow_mul,←pow_add]; congr 1 <;> ring
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by unfold exponent; simp only [Nat.mul_add,Nat.mul_one]; omega)

theorem parameters (m : ℕ) (hm : 3≤m) :
    0<step m ∧ step m*(m:ℚ)≤1/2 ∧ step m≤1/4 ∧
    (m.factorial:ℚ)*4^m*step m ≤ eta m/32 := by
  have hm' : (0:ℚ)<m := by exact_mod_cast (by omega : 0<m)
  have he₁ : 1+labelBits m≤exponent m := by unfold exponent; nlinarith
  have he₂ : 2≤exponent m := by unfold exponent; simp only [Nat.mul_add,Nat.mul_one]; omega
  have hr : (2:ℚ)*m≤2^exponent m := by
    calc
      (2:ℚ)*m ≤ (2:ℚ)*2^labelBits m := by gcongr; exact_mod_cast label_fits m
      _ = 2^(1+labelBits m) := by rw [pow_add,pow_one]
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) he₁
  have hq : (4:ℚ)≤2^exponent m := by
    exact (show (4:ℚ)=2^2 by norm_num).le.trans (pow_le_pow_right₀ (by norm_num) he₂)
  have h : (32:ℚ)*m.factorial*4^m*((m:ℚ)^2)^m ≤ 2^exponent m := by exact_mod_cast denominator_size m
  unfold eta step
  refine ⟨by positivity,?_,?_,?_⟩
  · rw [inv_mul_eq_div]; apply (div_le_iff₀ (by positivity)).mpr; linarith
  · rw [inv_eq_one_div]; apply (div_le_iff₀ (by positivity)).mpr; linarith
  · rw [inv_pow,←div_eq_mul_inv]
    field_simp
    nlinarith only [h]

theorem dyadic_decides {m : ℕ} (G : Labels m) (hm : 3≤m) (x : ℚ)
    (hx : |x-step m^m*G.continued (step m)|≤eta m/16) :
    G.hamiltonian ↔ eta m/2<x := by
  obtain ⟨ht,htm,htq,hb⟩ := parameters m hm
  exact (G.decision_threshold hm ht htm (by linarith) hb hx).1

end GeometricHamiltonian.Labels
