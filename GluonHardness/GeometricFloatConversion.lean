import GluonHardness.GeometricCoordinateBits
import GluonHardness.GeometricMedianDecision
import Complexity.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

namespace GeometricHamiltonian.BinaryReduction
open Turing.MultiTapeTM Labels SourceCountingReduction RationalInterpolationRuntime
variable {m : ℕ} (G : Labels m)

/-- Bound on the binary magnitude of an accurate answer, before accounting for significand bits. -/
def magnitudeBits (m : ℕ) := 2+(3+6*(m+1))*m+(m+1)*m+2*(exponent m+1)*m

private theorem bounded_pow {x : ℚ} {k : ℕ} (hx : 0≤x) (h : x≤(2:ℚ)^k) (n : ℕ) :
    x^n≤(2:ℚ)^(k*n) := by rw [pow_mul]; exact pow_le_pow_left₀ hx h n

theorem query_magnitude (hm : 3≤m) {i : ℕ} (hi : i<m.choose 2+1) {y : ℚ}
    (hy : G.relative y i) :
    ((2:ℚ)^magnitudeBits m)⁻¹ ≤ y ∧ y≤(2:ℚ)^magnitudeBits m := by
  have hb : (m+1:ℚ)≤(2:ℚ)^(m+1) := by exact_mod_cast (Nat.lt_two_pow_self (n:=m+1)).le
  have hb' : (m:ℚ)≤(2:ℚ)^(m+1) := by linarith
  have b₂ := bounded_pow (by positivity) hb 2
  have mc : (m.choose 2+1:ℚ)≤(m+1:ℚ)^2 := by exact_mod_cast query_count m
  have b₄ := bounded_pow (by positivity) (mc.trans b₂) 2
  have hu : upper m ≤ (2:ℚ)^(3+6*(m+1)) := by
    calc
      _ ≤ (2:ℚ)^3 * 2^((m+1)*2) * 2^((m+1)*2*2) :=
        mul_le_mul (mul_le_mul (by norm_num) (bounded_pow (Nat.cast_nonneg m) hb' 2)
          (sq_nonneg _) (by norm_num)) b₄ (sq_nonneg _) (by positivity)
      _ = _ := by rw [←pow_add,←pow_add]; congr 1; ring
  have hm' : (0:ℚ)<m := by exact_mod_cast (by omega : 0<m)
  have hu₀ : 0<upper m := by unfold upper; positivity
  have hU := bounded_pow hu₀.le hu m
  have hF : (m.factorial:ℚ)≤(2:ℚ)^((m+1)*m) :=
    (show (m.factorial:ℚ)≤(m:ℚ)^m by exact_mod_cast m.factorial_le_pow).trans (bounded_pow hm'.le hb' m)
  have hA : queryCeiling m≤(2:ℚ)^((m+1)*m+2*(exponent m+1)*m) := by
    unfold queryCeiling grid; rw [pow_add (2:ℚ) ((m+1)*m)]
    apply mul_le_mul hF _ (by positivity) (by positivity)
    simp only [←pow_mul]; exact le_of_eq (by congr 1; ring)
  have ⟨low,high⟩ := G.query_bounds hm hi
  have hlow : ((2:ℚ)^((3+6*(m+1))*m))⁻¹ ≤ G.oracleValue i := by
    exact (inv_anti₀ (pow_pos hu₀ m) hU).trans (by simpa only [oracleValue,inv_pow] using low)
  have hhigh : G.oracleValue i≤(2:ℚ)^((m+1)*m+2*(exponent m+1)*m) := high.trans hA
  have hε : ((2:ℚ)^bits m)⁻¹≤1/2 := by
    rw [one_div]; apply inv_anti₀ (by norm_num : (0:ℚ)<2)
    exact (show (2:ℚ)=2^1 by norm_num).le.trans (pow_le_pow_right₀ (by norm_num) (show 1≤Labels.bits m by dsimp [Labels.bits]; omega))
  have hpos : 0≤G.oracleValue i := (show 0≤((2:ℚ)^((3+6*(m+1))*m))⁻¹ by positivity).trans hlow
  have hxy := abs_le.mp (hy.trans (mul_le_mul_of_nonneg_right hε hpos))
  constructor
  · have h := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2)
        (show (3+6*(m+1))*m+1≤magnitudeBits m by unfold magnitudeBits; omega)
    have hb'' := inv_anti₀ (by positivity) h
    rw [pow_succ,mul_inv_rev] at hb''
    linarith
  · have h := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2)
        (show (m+1)*m+2*(exponent m+1)*m+1≤magnitudeBits m by unfold magnitudeBits; omega)
    rw [pow_succ] at h; linarith

/-- Signed integer significand times a signed binary power of two. -/
def convert (K : ℕ) (s e : ℤ) : Fraction :=
  let b := min (K+s.natAbs.size) e.natAbs
  if e<0 then (s,2^b) else (s*2^b,1)

@[fun_prop] theorem convert_time : ComputableInPolyTime (fun x : (ℕ×ℤ)×ℤ =>
    convert x.1.1 x.1.2 x.2) (encPair (encPair encUnary encIntBin) encIntBin) fractionEncoding := by
  unfold convert; fun_prop

theorem exact_float (K : ℕ) (s e : ℤ) (hlo : ((2:ℚ)^K)⁻¹≤(s:ℚ)*(2:ℚ)^e)
    (hhi : (s:ℚ)*(2:ℚ)^e≤(2:ℚ)^K) :
    (convert K s e).2≠0 ∧ value (convert K s e)=(s:ℚ)*(2:ℚ)^e := by
  have hp : (0:ℚ)<(2:ℚ)^e := by positivity
  have hs : (0:ℚ)<s := pos_of_mul_pos_left ((by positivity : (0:ℚ)<((2:ℚ)^K)⁻¹).trans_le hlo) hp.le
  have hsZ : 0<s := by exact_mod_cast hs
  have hs₁ : (1:ℚ)≤s := by exact_mod_cast (by omega : 1≤s)
  have hsbits : (s:ℚ)≤(2:ℚ)^s.natAbs.size := by
    exact_mod_cast (show s≤(2:ℤ)^s.natAbs.size by
      have h := Nat.lt_size_self s.natAbs
      exact (show s≤(s.natAbs:ℤ) from Int.le_natAbs).trans (by exact_mod_cast h.le))
  have he : e≤(K:ℤ) := (zpow_le_zpow_iff_right₀ (by norm_num : (1:ℚ)<2)).mp (by
    simp only [zpow_natCast]; exact (le_mul_of_one_le_left hp.le hs₁).trans hhi)
  have hneg : -(K:ℤ)≤(s.natAbs.size:ℤ)+e :=
    (zpow_le_zpow_iff_right₀ (by norm_num : (1:ℚ)<2)).mp (by
      rw [zpow_add₀ (by norm_num),zpow_neg,zpow_natCast,zpow_natCast]
      exact hlo.trans (mul_le_mul_of_nonneg_right hsbits hp.le))
  have cap : e.natAbs≤K+s.natAbs.size := by omega
  simp only [convert,min_eq_right cap]
  cases e with
  | ofNat n => simp [value,not_lt_of_ge (Int.natCast_nonneg n)]
  | negSucc n => simp [value,zpow_negSucc,div_eq_mul_inv]

theorem convert_query (hm : 3≤m) {i : ℕ} (hi : i<m.choose 2+1) (s e : ℤ)
    (h : G.relative ((s:ℚ)*(2:ℚ)^e) i) :
    (convert (magnitudeBits m) s e).2≠0 ∧ value (convert (magnitudeBits m) s e)=(s:ℚ)*(2:ℚ)^e :=
  let v := query_magnitude G hm hi h
  exact_float _ _ _ v.1 v.2

@[fun_prop] theorem magnitude_time : ComputableInPolyTime magnitudeBits encUnary encUnary := by
  unfold magnitudeBits; fun_prop

set_option maxHeartbeats 1500000 in
theorem convert_answer_time : ComputableInPolyTime (fun z : (ℕ×ℤ)×ℤ =>
    convert (magnitudeBits z.1.1) z.1.2 z.2) (encPair (encPair encUnary encIntBin) encIntBin) fractionEncoding := by
  have prep : ComputableInPolyTime (fun z : (ℕ×ℤ)×ℤ => ((magnitudeBits z.1.1,z.1.2),z.2))
      (encPair (encPair encUnary encIntBin) encIntBin) (encPair (encPair encUnary encIntBin) encIntBin) := by fun_prop
  have h := convert_time.comp prep
  exact h

end GeometricHamiltonian.BinaryReduction
