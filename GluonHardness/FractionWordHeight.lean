import GluonHardness.ScalarProductField
import GluonHardness.BinaryPreparationCost

namespace Color.FractionWordHeight
open BinaryScatteringPreparation SourceCountingReduction RationalInterpolationRuntime GaussianRecoveryRuntime

def Bound (b : ℕ) (r : Fraction) := r.1.natAbs≤2^b ∧ r.2.natAbs≤2^b

theorem mono {b c r} (h : Bound b r) (hc : b≤c) : Bound c r :=
  ⟨h.1.trans (Nat.pow_le_pow_right (by decide) hc),h.2.trans (Nat.pow_le_pow_right (by decide) hc)⟩

theorem zero (b : ℕ) : Bound b (0,1) := ⟨by simp [Nat.one_le_two_pow],by simp [Nat.one_le_two_pow]⟩
theorem one (b : ℕ) : Bound b (1,1) := ⟨by simp [Nat.one_le_two_pow],by simp [Nat.one_le_two_pow]⟩

theorem mul {b c r s} (h : Bound b r) (j : Bound c s) : Bound (b+c) (mulFraction r s) := by
  simp only [Bound,mulFraction,Int.natAbs_mul,pow_add]
  exact ⟨Nat.mul_le_mul h.1 j.1,Nat.mul_le_mul h.2 j.2⟩

theorem neg {b r} (h : Bound b r) : Bound b (negative r) := by simpa [Bound,negative] using h
theorem inv {b r} (h : Bound b r) : Bound b (invert r) := by
  unfold invert; split; exact zero _; exact ⟨h.2,h.1⟩

theorem add {b c r s} (h : Bound b r) (j : Bound c s) : Bound (b+c+1) (addFraction r s) := by
  have hm := Int.natAbs_add_le (r.1*s.2) (s.1*r.2)
  simp only [Int.natAbs_mul] at hm
  have A := Nat.mul_le_mul h.1 j.2
  have B := Nat.mul_le_mul j.1 h.2
  have D := Nat.mul_le_mul h.2 j.2
  rw [Nat.mul_comm (2^c) (2^b)] at B
  simp only [Bound,addFraction,Int.natAbs_mul,pow_succ,pow_add]
  constructor <;> omega

theorem sub {b c r s} (h : Bound b r) (j : Bound c s) : Bound (b+c+1) (subFraction r s) := by
  simpa [subFraction,addFraction,negative,sub_eq_add_neg] using add h (neg j)

theorem sum_abs (xs : List ℤ) (B : ℕ) (h : ∀ x∈xs,x.natAbs≤B) : xs.sum.natAbs≤xs.length*B := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have h₁ := h a (by simp)
    have h₂ := ih (fun z hz => h z (by simp [hz]))
    have h₃ := Int.natAbs_add_le a xs.sum
    simp only [List.sum_cons,List.length_cons,Nat.succ_mul]; omega

theorem denominator (xs : List Fraction) (b : ℕ) (h : ∀ x∈xs,Bound b x) :
    (commonDenominator xs).natAbs≤2^(b*xs.length) := by
  induction xs with
  | nil => simp [commonDenominator]
  | cons a xs ih =>
    have h₁ := (h a (by simp)).2
    have h₂ := ih (fun z hz => h z (by simp [hz]))
    simpa only [commonDenominator,List.map_cons,List.prod_cons,Int.natAbs_mul,List.length_cons,Nat.mul_add,
      Nat.mul_one,pow_add,mul_comm] using Nat.mul_le_mul h₁ h₂

theorem sum (xs : List Fraction) (b : ℕ) (h : ∀ x∈xs,Bound b x) :
    Bound (xs.length+(xs.length+1)*b) (sumFractions xs) := by
  let D := commonDenominator xs
  have hD := denominator xs b h
  have hh (r : Fraction) (hr : r∈xs) : (r.1*(D/r.2)).natAbs≤2^((xs.length+1)*b) := by
    have hd : r.2∣D := List.dvd_prod (List.mem_map.mpr ⟨r,hr,rfl⟩)
    rw [Int.natAbs_mul,Int.natAbs_ediv_of_dvd hd,Nat.add_mul,Nat.one_mul,pow_add,mul_comm (2^(xs.length*b))]
    apply Nat.mul_le_mul (h r hr).1
    exact (Nat.div_le_self ..).trans (by simpa [D,Nat.mul_comm] using hD)
  have H := sum_abs (xs.map (fun r => r.1*(D/r.2))) (2^((xs.length+1)*b)) (by
    intro z hz; obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hz; exact hh r hr)
  simp only [List.length_map] at H
  constructor
  · rw [pow_add]; exact H.trans (Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n:=xs.length)).le)
  · exact hD.trans (Nat.pow_le_pow_right (by decide) (by nlinarith))

theorem input {n L} (p : Fin n → RationalMomentumHeight.Q4) (hp : ∀ i,RationalMomentumHeight.Height L (p i))
    (s : Mask) (j : Fin 4) : Bound ((n+1)*(L+1)) (coord (encoded p) s j) := by
  let xs := (List.range (encoded p).length).map fun i => if s.getD i false then nonzeroDen (item (encoded p) i j) else (0,1)
  have hl : xs.length=n := by simp [xs,encoded]
  have hd (r) (hr : r∈xs) : Bound L r := by
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hr
    have hi : k<n := by simpa [encoded] using List.mem_range.mp hk
    let i : Fin n := ⟨k,hi⟩
    have he : item (encoded p) k j=rat (p i j) := by
      fin_cases j <;> simp [item,encoded,component,List.getD_eq_getElem?_getD,hi,i]
    split
    · rw [he]; simp only [nonzeroDen,rat,Int.natCast_eq_zero,Rat.den_ne_zero,ite_false]
      refine ⟨?_,?_⟩
      · exact_mod_cast (show ((p i j).num.natAbs:ℤ)≤(2:ℤ)^L by rw [Int.natCast_natAbs]; exact (hp i j).1)
      · simpa using (hp i j).2
    · exact zero _
  have hh := sum xs L hd
  rw [hl] at hh
  exact mono hh (by nlinarith)

end Color.FractionWordHeight
