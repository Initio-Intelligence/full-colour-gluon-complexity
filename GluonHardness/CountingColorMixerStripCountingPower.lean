import GluonHardness.CountingColorMixerStripCounting

/-! Iterating the actual fixed-boundary strip fiber gives the established
full transfer operator, including its exact 64-color even-length formula. -/
noncomputable section
namespace CountingColorMixerStripCounting
open CountingColorMixerTransfer
open scoped BigOperators
set_option maxHeartbeats 1000000

 theorem fullPower_succ_right {q : Nat} (n : Nat) (f : Vector q) :
    fullPower (n+1) f=fullPower n (fullApply f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change fullApply (fullPower (n+1) f)=fullApply (fullPower n (fullApply f))
    rw [ih]

 theorem weighted_count {q : Nat} (n : Nat) (f : Vector q) (l : Pair q) :
    (∑r : Pair q,(count n l r : Rat)*f r)=fullPower (n+1) f l := by
  induction n generalizing f l with
  | zero => simp only [count_zero,fullPower,fullApply]
  | succ n ih =>
    simp_rw [count_succ,Nat.cast_sum,Nat.cast_mul,Finset.sum_mul]
    rw [Finset.sum_comm]
    simp_rw [mul_assoc,←Finset.mul_sum]
    change (∑m : Pair q,(count n l m : Rat)*fullApply f m)=_
    rw [ih]
    exact congrFun (fullPower_succ_right (n+1) f).symm l

 theorem count_eq_fullPower {q : Nat} (n : Nat) (l r : Pair q) :
    (count n l r : Rat)=fullPower (n+1) (fun p=>if p=r then 1 else 0) l := by
  classical
  simpa only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true] using
    weighted_count n (fun p=>if p=r then 1 else 0) l

 theorem weighted_even_64 (r : Nat) (hr : 1≤r) (f : Vector 64) (l : Pair 64) :
    (∑p : Pair 64,(count (2*r-1) l p : Rat)*f p)=
      (63 : Rat)^(4*r)*((63 : Rat)^(2*r)*project f l+residual f l) := by
  rw [weighted_count,show 2*r-1+1=2*r by omega,fullPower_even (by decide) f r hr]
  norm_num

 theorem count_even_64 (r : Nat) (hr : 1≤r) (l p : Pair 64) :
    (count (2*r-1) l p : Rat)=
      (63 : Rat)^(4*r)*((63 : Rat)^(2*r)*project (fun x=>if x=p then 1 else 0) l+
        residual (fun x=>if x=p then 1 else 0) l) := by
  classical
  simpa only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true] using
    weighted_even_64 r hr (fun x=>if x=p then 1 else 0) l

#print axioms count_eq_fullPower
#print axioms count_even_64
end CountingColorMixerStripCounting
