import GluonHardness.GeometricReconstructionError
import Mathlib.Data.Nat.Choose.Bounds

namespace GeometricHamiltonian.Labels

def bits (m : ℕ) : ℕ :=
  let L := labelBits m
  let M := m.choose 2
  let b := exponent m
  4+2*L*m+2*L+(1+4*L)*M+(3+6*L)*M+L*m+2*(b+1)*m+b*M

private theorem pow_mono {x : ℚ} {k : ℕ} (hx : 0≤x) (h : x≤(2:ℚ)^k) (n : ℕ) :
    x^n≤(2:ℚ)^(k*n) := by rw [pow_mul]; exact pow_le_pow_left₀ hx h n

theorem query_count (m : ℕ) : m.choose 2+1≤(m+1)^2 := by
  exact (Nat.add_le_add_right (Nat.choose_le_pow m 2) 1).trans (by rw [show (m+1)^2=m^2+2*m+1 by ring]; omega)

theorem budget_order (m : ℕ) : bits m ≤ 64*(m+1)^3*labelBits m := by
  let L := labelBits m
  have hL : 1≤L := by unfold L labelBits; omega
  have hb : exponent m ≤ 10*(m+1)*L := by
    unfold exponent; change 5+2*m+L*(3*m+1)≤_
    nlinarith [Nat.mul_le_mul_right m hL]
  have hM := Nat.choose_le_pow m 2
  unfold bits
  change 4+2*L*m+2*L+(1+4*L)*m.choose 2+(3+6*L)*m.choose 2+L*m+
    2*(exponent m+1)*m+exponent m*m.choose 2 ≤ _
  calc
    _ ≤ 4+2*L*m+2*L+(1+4*L)*m^2+(3+6*L)*m^2+L*m+
        2*(10*(m+1)*L+1)*m+10*(m+1)*L*m^2 := by gcongr
    _ ≤ 64*(m+1)^3*L := by nlinarith [Nat.mul_le_mul_right m hL,Nat.mul_le_mul_right (m^2) hL]

theorem precision_bits (m : ℕ) (hm : 3≤m) : ((2:ℚ)^bits m)⁻¹ ≤ requested m := by
  let L := labelBits m
  let M := m.choose 2
  let b := exponent m
  have hL : m+1≤2^L := by simpa [L,labelBits,Nat.log2_eq_log_two] using (Nat.lt_pow_succ_log_self (b:=2) (by decide) m)
  have h₁ : (m+1:ℚ)≤(2:ℚ)^L := by exact_mod_cast hL
  have h₂ : (m:ℚ)≤(2:ℚ)^L := by linarith
  have hm' : (0:ℚ)<m := by exact_mod_cast (by omega : 0<m)
  have hM : (M+1:ℚ)≤(2:ℚ)^(2*L) := by
    calc
      _ ≤ (m+1:ℚ)^2 := by exact_mod_cast query_count m
      _ ≤ _ := by simpa [Nat.mul_comm] using pow_mono (by positivity) h₁ 2
  have hq := pow_mono (show (0:ℚ)≤M+1 by positivity) hM 2
  have hq' : (M+1:ℚ)^2≤(2:ℚ)^(4*L) := by convert hq using 2 <;> ring
  have hB : 1+(M+1:ℚ)^2≤(2:ℚ)^(1+4*L) := by
    rw [pow_add,pow_one]; have := one_le_pow₀ (by norm_num : (1:ℚ)≤2) (n:=4*L); linarith
  have hv := pow_mono (by positivity) hB M
  have hm₂ := pow_mono (Nat.cast_nonneg m) h₂ 2
  have hu : upper m≤(2:ℚ)^(3+6*L) := by
    calc
      _ ≤ (2:ℚ)^3*2^(L*2)*2^(4*L) := mul_le_mul (mul_le_mul (by norm_num) hm₂ (sq_nonneg _) (by norm_num))
        hq' (sq_nonneg _) (by positivity)
      _ = _ := by rw [←pow_add,←pow_add]; congr 1; ring
  have huM := pow_mono (show 0≤upper m by unfold upper; positivity) hu M
  have hf : (m.factorial:ℚ)≤(2:ℚ)^(L*m) :=
    (show (m.factorial:ℚ)≤(m:ℚ)^m by exact_mod_cast m.factorial_le_pow).trans (pow_mono hm'.le h₂ m)
  have hA : queryCeiling m ≤ (2:ℚ)^(L*m+2*(b+1)*m) := by
    unfold queryCeiling grid
    rw [pow_add (2:ℚ) (L*m)]
    apply mul_le_mul hf _ (by positivity) (by positivity)
    rw [←pow_mul,←pow_mul]; exact le_of_eq (by unfold b; congr 1; ring)
  have hginv : (step m^M)⁻¹ = (2:ℚ)^(b*M) := by simp [step,b,pow_mul]
  have hη := pow_mono (sq_nonneg (m:ℚ)) hm₂ m
  have hg : 0<gain m := by unfold gain interpolationBound upper queryCeiling grid step; positivity
  have hprod : (16:ℚ)*((m:ℚ)^2)^m*gain m ≤ (2:ℚ)^bits m := by
    change 16*((m:ℚ)^2)^m*((M+1:ℚ)*interpolationBound M*upper m^M*queryCeiling m*(step m^M)⁻¹)≤_
    rw [hginv]
    calc
      _ ≤ (2:ℚ)^4*2^(L*2*m)*(2^(2*L)*2^((1+4*L)*M)*2^((3+6*L)*M)*
          2^(L*m+2*(b+1)*m)*2^(b*M)) := by
        have hu₀ : 0≤upper m := by unfold upper; positivity
        have ha₀ : 0≤queryCeiling m := by unfold queryCeiling grid; positivity
        unfold interpolationBound; gcongr <;> first | positivity | assumption | norm_num
      _ = _ := by simp only [←pow_add]; congr 1; unfold bits; dsimp [M,L,b]; ring
  unfold requested eta
  rw [inv_pow]
  field_simp
  linarith only [hprod]

end GeometricHamiltonian.Labels
