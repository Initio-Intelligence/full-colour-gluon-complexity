import GluonHardness.EncodedParentCoordinates

/-! Exact integer-fraction normalization of raw physical oracle replies. -/
namespace EncodedOracleRescaling

def rescale (n k : Nat) (y : Int × Int) : Int × Int :=
  (y.1,y.2*7776*(List.replicate (k*(n*(n+1))) (2 : Int)).prod)

theorem valid (n k : Nat) (y : Int × Int) (hy : y.2≠0) : (rescale n k y).2≠0 := by
  simp only [rescale,List.prod_replicate]
  exact mul_ne_zero (mul_ne_zero hy (by norm_num)) (pow_ne_zero _ (by norm_num))

theorem value (n k : Nat) (y : Int × Int) :
    ((rescale n k y).1 : Rat)/(rescale n k y).2=
      ((1/2 : Rat)^k)^(n*(n+1))*((y.1 : Rat)/y.2)/7776 := by
  simp only [rescale,List.prod_replicate,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
  simp only [div_eq_mul_inv,mul_inv_rev,one_mul,inv_pow,pow_mul]
  ring

#print axioms valid
#print axioms value
end EncodedOracleRescaling
