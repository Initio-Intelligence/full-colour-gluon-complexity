import GluonHardness.EncodedCountingColorMixerStrip

/-! Arithmetic identities for the direct numeric successor formula. -/
namespace EncodedCountingColorMixerStripArithmetic
open EncodedCountingColorMixerStrip
set_option maxHeartbeats 4000000
set_option maxRecDepth 2000

def swapNumber (a b x : Nat) : Nat := if x=a then b else if x=b then a else x

theorem next_old (n d : Nat) (hd : d<32*(n+1)) :
    next (n+1) d=swapNumber (32*n+18) (32*(n+1)+8)
      (swapNumber (32*n+25) (32*(n+1)) (next n d)) := by
  have hj : d%32<32 := Nat.mod_lt _ (by omega)
  have hk : d/32≤n := by omega
  unfold next swapNumber
  generalize d/32=k at *
  generalize d%32=j at *
  interval_cases j <;> norm_num [nextTable] <;> (try split_ifs) <;> omega

theorem next_new (n : Nat) (j : Fin 32) :
    next (n+1) (32*(n+1)+j.val)=
      swapNumber (32*n+18) (32*(n+1)+8)
        (swapNumber (32*n+25) (32*(n+1)) (32*(n+1)+nextTable.getD j.val 0)) := by
  have hd : (32*(n+1)+j.val)/32=n+1 := by omega
  have hm : (32*(n+1)+j.val)%32=j.val := by omega
  unfold next swapNumber
  rw [hd,hm]
  fin_cases j <;> norm_num [nextTable] <;> (try split_ifs) <;> omega

#print axioms next_old
#print axioms next_new
end EncodedCountingColorMixerStripArithmetic
