import GluonHardness.EncodedOracleRescaling
import Mathlib.Data.Rat.Floor

/-! Executable signed-fraction rounding and final power-of-eight division. -/
namespace EncodedColoringRounding

def powerEight (n : Nat) : Int := (List.replicate n (8 : Int)).prod

def positiveDenominator (y : Int × Int) : Int × Int :=
  if y.2<0 then (-y.1,-y.2) else y

def rounded (m : Nat) (y : Int × Int) : Int :=
  let z := positiveDenominator y
  (2*powerEight m*z.1+z.2)/(2*z.2)

def finalCount (m v : Nat) (y : Int × Int) : Int :=
  (powerEight v*rounded m y)/powerEight m

theorem powerEight_eq (n : Nat) : powerEight n=(8 : Int)^n := by
  simp [powerEight]

theorem denominator_pos (y : Int × Int) (hy : y.2≠0) :
    0<(positiveDenominator y).2 := by
  unfold positiveDenominator
  split_ifs with h <;> omega

theorem fraction_eq (y : Int × Int) :
    ((positiveDenominator y).1 : Rat)/(positiveDenominator y).2=(y.1 : Rat)/y.2 := by
  unfold positiveDenominator
  split_ifs <;> simp

theorem floor_div (a b : Int) (hb : 0<b) :
    Int.floor ((a : Rat)/b)=a/b := by
  have ht : (b.toNat : Int)=b := Int.toNat_of_nonneg hb.le
  have hq : (b.toNat : Rat)=(b : Rat) := by exact_mod_cast ht
  simpa only [ht,hq] using Rat.floor_intCast_div_natCast a b.toNat

theorem rounded_correct (m : Nat) (y : Int × Int) (hy : y.2≠0) :
    rounded m y=Int.floor ((8 : Rat)^m*((y.1 : Rat)/y.2)+1/2) := by
  have hd := denominator_pos y hy
  have hdq : ((positiveDenominator y).2 : Rat)≠0 := by exact_mod_cast ne_of_gt hd
  rw [← fraction_eq y]
  have he : (8 : Rat)^m * ((positiveDenominator y).1 : Rat)/(positiveDenominator y).2+1/2=
      ((2*powerEight m*(positiveDenominator y).1+(positiveDenominator y).2 : Int) : Rat)/
        ((2*(positiveDenominator y).2 : Int) : Rat) := by
    simp only [Int.cast_add,Int.cast_mul,Int.cast_ofNat,powerEight_eq,Int.cast_pow]
    field_simp
  rw [← mul_div_assoc,he,floor_div _ _ (by omega)]
  rfl

theorem finalCount_correct (m v : Nat) (y : Int × Int) (hy : y.2≠0) :
    finalCount m v y=((8 : Int)^v*Int.floor ((8 : Rat)^m*((y.1 : Rat)/y.2)+1/2))/(8 : Int)^m := by
  simp only [finalCount,powerEight_eq,rounded_correct m y hy]

#print axioms rounded_correct
#print axioms finalCount_correct
end EncodedColoringRounding
