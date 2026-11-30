import GluonHardness.RationalInterpolationRuntime

/-! Binary integer bisection with fixed initial interval and a polynomial-time
sign test. This generic executable component does not postulate an algebraic
real approximation algorithm; the sign-test instantiation is separate. -/
namespace SourceCountingReduction.FixedCouplingBisection
open Turing.MultiTapeTM RationalInterpolationRuntime
set_option maxHeartbeats 1000000

def step (test : Fraction → Bool) (W : Int) (s : Fraction) : Fraction :=
  let mid := (2*s.1+W,2*s.2)
  (if test mid then mid.1 else 2*s.1,mid.2)

def run (test : Fraction → Bool) (W : Int) (initial : Fraction) (k : Nat) : Fraction :=
  (step test W)^[k] initial

theorem run_zero (test : Fraction → Bool) (W : Int) (initial : Fraction) :
    run test W initial 0=initial := rfl

theorem run_succ (test : Fraction → Bool) (W : Int) (initial : Fraction) (k : Nat) :
    run test W initial (k+1)=step test W (run test W initial k) :=
  Function.iterate_succ_apply' _ _ _

theorem step_denominator (test : Fraction → Bool) (W : Int) (s : Fraction) :
    (step test W s).2=2*s.2 := rfl

theorem run_denominator (test : Fraction → Bool) (W : Int) (initial : Fraction) (k : Nat) :
    (run test W initial k).2=initial.2*2^k := by
  induction k with
  | zero => simp [run]
  | succ k ih => rw [run_succ,step_denominator,ih,pow_succ]; ring

def weight (W : Int) (s : Fraction) : Nat := s.1.natAbs+s.2.natAbs+W.natAbs

theorem step_weight (test : Fraction → Bool) (W : Int) (s : Fraction) :
    weight W (step test W s)≤2*weight W s := by
  have hh := Int.natAbs_add_le (2*s.1) W
  norm_num only [Int.natAbs_mul] at hh
  dsimp only [weight,step]
  split_ifs <;> norm_num only [Int.natAbs_mul] <;> omega

theorem run_weight (test : Fraction → Bool) (W : Int) (initial : Fraction) (k : Nat) :
    weight W (run test W initial k)≤weight W initial*2^k := by
  induction k with
  | zero => simp [run]
  | succ k ih =>
    rw [run_succ]
    have hh := (step_weight test W (run test W initial k)).trans (Nat.mul_le_mul_left 2 ih)
    simpa only [pow_succ] using hh.trans_eq (by ring)

theorem run_encoding_length (test : Fraction → Bool) (W : Int) (initial : Fraction) (k : Nat) :
    (fractionEncoding (run test W initial k)).length≤3*(weight W initial).size+6*k+10 := by
  have hh := run_weight test W initial k
  have h1 : (run test W initial k).1.natAbs≤weight W initial*2^k := by dsimp only [weight] at hh ⊢; omega
  have h2 : (run test W initial k).2.natAbs≤weight W initial*2^k := by dsimp only [weight] at hh ⊢; omega
  have hpow := Nat.size_pow_le 2 k
  have hmul := Nat.size_mul_le (weight W initial) (2^k)
  have hs1 := Nat.size_le_size h1
  have hs2 := Nat.size_le_size h2
  simp only [fractionEncoding,length_encPair,length_encIntBin]
  have htwo : Nat.size 2=2 := by decide
  rw [htwo] at hpow
  omega

theorem step_polytime (test : Fraction → Bool) (W : Int)
    (ht : ComputableInPolyTime test fractionEncoding encBool) :
    ComputableInPolyTime (step test W) fractionEncoding fractionEncoding := by
  have hmid : ComputableInPolyTime (fun s : Fraction=>(2*s.1+W,2*s.2)) fractionEncoding fractionEncoding := by fun_prop
  have hb := ht.comp hmid
  unfold step
  fun_prop

attribute [local irreducible] step run weight

theorem run_polytime (test : Fraction → Bool) (W : Int) (initial : Fraction)
    (ht : ComputableInPolyTime test fractionEncoding encBool) :
    ComputableInPolyTime (run test W initial) encUnary fractionEncoding := by
  unfold run
  apply ComputableInPolyTime.of_tidy
  apply ComputableTidilyInPolyTime.iterate
    (count := fun k : Nat=>k) (init := fun _=>initial) (step := step test W)
    (bound := fun k=>3*(weight W initial).size+6*k+10)
    (show ComputableTidilyInPolyTime (fun k : Nat=>k) encUnary encUnary from .id')
    (show ComputableInPolyTime (fun _ : Nat=>initial) encUnary fractionEncoding by fun_prop).tidy
    (step_polytime test W ht).tidy
  · simpa only [encUnary_apply,List.length_replicate] using
      (show PolyBounded (fun k : Nat=>k) (fun k=>3*(weight W initial).size+6*k+10) from
        ((PolyBounded.const _).add ((PolyBounded.const 6).mul PolyBounded.self)).add (PolyBounded.const 10))
  · intro k i hi
    have hh : (fractionEncoding (run test W initial i)).length≤3*(weight W initial).size+6*k+10 := by
      calc
        _ ≤ 3*(weight W initial).size+6*i+10 := run_encoding_length test W initial i
        _ ≤ _ := by omega
    simpa only [run] using hh

#print axioms run_polytime
end SourceCountingReduction.FixedCouplingBisection
