import GluonHardness.BinaryScatteringPreparation
import GluonHardness.FixedCouplingBisectionSemantics
import GluonHardness.DyadicCircuitEvaluation

namespace Color.BinaryQuadraticRounding
open Turing.MultiTapeTM SourceCountingReduction RationalInterpolationRuntime GaussianRecoveryRuntime
open FixedCouplingBisection BinaryScatteringPreparation DyadicCircuitEvaluation
set_option maxHeartbeats 1000000
abbrev Pair := Fraction × Fraction
abbrev pairEnc := encPair fractionEncoding fractionEncoding

def test (s : Fraction) : Bool := decide (s.1*s.1≤3*s.2*s.2)
def sqrtApprox := run test 1 (1,1)

theorem sqrtApprox_den (k : ℕ) : (sqrtApprox k).2=2^k := by
  simpa [sqrtApprox] using run_denominator test 1 ((1,1):Fraction) k

theorem sqrtApprox_error (k : ℕ) : |(value (sqrtApprox k):ℝ)-Real.sqrt 3|≤1/(2:ℝ)^k := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
  have hp := Real.sqrt_nonneg (3:ℝ)
  have h := run_error test 1 ((1,1):Fraction) (Real.sqrt 3) (by decide) (by decide)
    (by norm_num [lower,upper]; nlinarith) (by
      intro s hd hl hu
      simp only [test,decide_eq_true_eq,lower] at *
      have hden : 0<(s.2:ℝ) := by exact_mod_cast hd
      rw [div_le_iff₀ hden]
      have hn : 0≤(s.1:ℝ) := by
        norm_num at hl
        have hh := (le_div_iff₀ hden).mp hl
        linarith
      constructor
      · intro h
        have hh : (s.1:ℝ)*s.1≤3*s.2*s.2 := by exact_mod_cast h
        apply (sq_le_sq₀ hn (mul_nonneg hp hden.le)).mp
        rw [mul_pow,hs]; nlinarith
      · intro h
        have hh := mul_self_le_mul_self hn h
        rw [show (Real.sqrt 3*(s.2:ℝ))*(Real.sqrt 3*s.2)=3*s.2*s.2 by
          linear_combination (s.2:ℝ)^2*hs] at hh
        exact_mod_cast hh) k
  simpa [sqrtApprox,lower,value,div_pow] using h

@[fun_prop] theorem sqrtApprox_polytime : ComputableInPolyTime sqrtApprox encUnary fractionEncoding := by
  apply run_polytime; unfold test; fun_prop

def normalize (r : Fraction) : Fraction := if r.2<0 then (-r.1,-r.2) else r
def nearest (b : ℕ) (r : Fraction) : ℤ :=
  let s := normalize r
  (2*(2:ℤ)^b*s.1+s.2)/(2*s.2)

theorem normalize_spec {r : Fraction} (hd : r.2≠0) :
    0<(normalize r).2 ∧ value (normalize r)=value r := by
  unfold normalize; split <;> simp_all [value]; omega

theorem nearest_error (b : ℕ) {r : Fraction} (hd : r.2≠0) :
    |decode b (nearest b r)-(value r:ℝ)|≤(1/2)/(2:ℝ)^b := by
  obtain ⟨hpos,hval⟩ := normalize_spec hd
  let s := normalize r
  have hD : 0<2*s.2 := by dsimp [s]; omega
  let N := 2*(2:ℤ)^b*s.1+s.2
  have he := Int.emod_add_ediv_mul N (2*s.2)
  have hrem := Int.emod_nonneg N (ne_of_gt hD)
  have hrem' := Int.emod_lt_of_pos N hD
  have hlo : N-2*s.2 ≤ N/(2*s.2)*(2*s.2) := by omega
  have hhi : N/(2*s.2)*(2*s.2) ≤ N := by omega
  have ha : (2:ℝ)^b>0 := by positivity
  have hd' : 0<(s.2:ℝ) := by exact_mod_cast hpos
  have hlo' : 2*(2:ℝ)^b*s.1+s.2-2*s.2 ≤ (nearest b r:ℝ)*(2*s.2) := by exact_mod_cast hlo
  have hhi' : (nearest b r:ℝ)*(2*s.2) ≤ 2*(2:ℝ)^b*s.1+s.2 := by exact_mod_cast hhi
  rw [←hval,abs_le]; change -(1/2/(2:ℝ)^b)≤ (nearest b r:ℝ)/2^b-((value s:ℚ):ℝ) ∧ _
  simp only [value,Rat.cast_div,Rat.cast_intCast,decode]
  constructor <;> field_simp <;> linarith

theorem nearest_polytime : ComputableInPolyTime (fun t : ℕ×Fraction => nearest t.1 t.2)
    (encPair encUnary fractionEncoding) encIntBin := by
  unfold nearest normalize; fun_prop


def width (s : Fraction) := (encIntBin s.1).length
def precision (b : ℕ) (s : Fraction) := b+width s+1

def approximate (b : ℕ) (z : Pair) :=
  nearest b (addFraction z.1 (mulFraction z.2 (sqrtApprox (precision b z.2))))

theorem abs_bound (s : Fraction) (hd : s.2≠0) : |(value s:ℝ)|≤(2:ℝ)^width s := by
  have hd' : 1≤|s.2| := Int.one_le_abs hd
  have hD : (1:ℝ)≤|(s.2:ℝ)| := by exact_mod_cast hd'
  have hn : s.1.natAbs ≤ 2^width s := by
    rw [width,length_encIntBin,pow_succ]
    have h := Nat.lt_size_self s.1.natAbs
    omega
  calc
    |(value s:ℝ)| = |(s.1:ℝ)|/|(s.2:ℝ)| := by simp [value,abs_div]
    _ ≤ |(s.1:ℝ)| := div_le_self (abs_nonneg _) hD
    _ ≤ _ := by
      exact_mod_cast (show |s.1|≤(2:ℤ)^width s by rw [←Int.natCast_natAbs]; exact_mod_cast hn)

theorem approximate_error (b : ℕ) (z : Pair) (hr : z.1.2≠0) (hi : z.2.2≠0) :
    |decode b (approximate b z)-((value z.1:ℝ)+(value z.2:ℝ)*Real.sqrt 3)|≤1/(2:ℝ)^b := by
  let k := precision b z.2
  let t := sqrtApprox k
  have ht : t.2≠0 := by dsimp [t]; rw [sqrtApprox_den]; positivity
  have hq := (show Rep z.1 (value z.1) from ⟨hr,rfl⟩).plus
    ((show Rep z.2 (value z.2) from ⟨hi,rfl⟩).times (show Rep t (value t) from ⟨ht,rfl⟩))
  have hw := nearest_error b hq.1
  rw [hq.2,Rat.cast_add,Rat.cast_mul] at hw
  have rem : |(value z.2:ℝ)*((value t:ℝ)-Real.sqrt 3)|≤(1/2)/(2:ℝ)^b := by
    rw [abs_mul]
    apply (mul_le_mul (abs_bound _ hi) (sqrtApprox_error k) (abs_nonneg _) (by positivity)).trans
    dsimp [k,precision]; rw [pow_succ,pow_add]; field_simp; ring_nf; rfl
  have he := abs_add_le (decode b (approximate b z) - ((value z.1:ℝ)+(value z.2:ℝ)*(value t:ℝ)))
    ((value z.2:ℝ)*((value t:ℝ)-Real.sqrt 3))
  rw [show decode b (approximate b z) - ((value z.1:ℝ)+(value z.2:ℝ)*(value t:ℝ))+
    ((value z.2:ℝ)*((value t:ℝ)-Real.sqrt 3))=decode b (approximate b z)-((value z.1:ℝ)+(value z.2:ℝ)*Real.sqrt 3) by ring] at he
  change |decode b (approximate b z)-_|≤_ at hw
  exact he.trans ((add_le_add hw rem).trans_eq (by ring))

theorem approximate_polytime : ComputableInPolyTime (fun t : ℕ×Pair => approximate t.1 t.2)
    (encPair encUnary pairEnc) encIntBin := by
  let E := encPair encUnary pairEnc
  have hb : ComputableInPolyTime (fun t : ℕ×Pair => t.1) E encUnary := by fun_prop
  have hr : ComputableInPolyTime (fun t : ℕ×Pair => t.2.1) E fractionEncoding := by fun_prop
  have hi : ComputableInPolyTime (fun t : ℕ×Pair => t.2.2) E fractionEncoding := by fun_prop
  have hw := (ComputableInPolyTime.encoding_length encIntBin).comp hi.fst'
  have hk : ComputableInPolyTime (fun t : ℕ×Pair => precision t.1 t.2.2) E encUnary := by
    unfold precision width; fun_prop
  have ht := sqrtApprox_polytime.comp hk
  have hm := mulFraction_polytime.comp (hi.prod ht)
  have ha := addFraction_polytime.comp (hr.prod hm)
  have h := nearest_polytime.comp (hb.prod ha)
  exact h

end Color.BinaryQuadraticRounding
