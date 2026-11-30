import GluonHardness.GeometricBinaryQueries

namespace GeometricHamiltonian.BinaryReduction
open Labels SourceCountingReduction RationalInterpolationRuntime
variable {m : ℕ} (G : Labels m)

def coordBits (m : ℕ) := exponent m+2+3*labelBits m

theorem coord_order (m : ℕ) : coordBits m≤16*(m+1)*labelBits m := by
  have h : 1≤labelBits m := by unfold labelBits; omega
  unfold coordBits exponent
  nlinarith [Nat.mul_le_mul_right m h]

theorem coordinate_height (hm : 3≤m) {i : ℕ} (hi : i<m.choose 2+1) (j : Fin m) :
    let p := coordinates m (label G j)
    let B := (2:ℤ)^coordBits m
    |p.1|≤B ∧ |((i:ℤ)+1)*p.2|≤B ∧ 0<2*D m ∧ 2*D m≤B := by
  let l := labelBits m
  let a : ℤ := (G.left j).val
  let b : ℤ := (G.right j).val
  have ha : 0≤a := Int.natCast_nonneg _
  have hb : 0≤b := Int.natCast_nonneg _
  have ham : a<m := by dsimp [a]; exact_mod_cast (G.left j).isLt
  have hbm : b<m := by dsimp [b]; exact_mod_cast (G.right j).isLt
  have hD : 1≤D m := by unfold D; exact one_le_pow₀ (by norm_num)
  have hL : (m:ℤ)≤(2:ℤ)^l := by exact_mod_cast label_fits m
  have hr : (i:ℤ)+1≤(m:ℤ)^2+1 := by exact_mod_cast ((by omega : i+1≤m.choose 2+1).trans (Nat.add_le_add_right (Nat.choose_le_pow m 2) 1))
  have hm' : (3:ℤ)≤m := by exact_mod_cast hm
  have hmx : |a+b+2|≤2*m := by rw [abs_le]; omega
  have hmy : |a-b|≤m := by rw [abs_le]; omega
  have hscale : (2:ℤ)^coordBits m=4*D m*((2:ℤ)^l)^3 := by
    unfold coordBits D; rw [pow_add,pow_add,Nat.mul_comm 3 (labelBits m),pow_mul]; dsimp [l]; ring
  have hlo : (1:ℤ)≤2^l := one_le_pow₀ (by norm_num)
  have hLo : (m:ℤ)≤((2:ℤ)^l)^3 :=
    hL.trans (by simpa using pow_le_pow_right₀ hlo (show 1≤3 by decide))
  dsimp only
  rw [hscale]
  change |(D m+1)*(a+b+2)|≤_ ∧ |((i:ℤ)+1)*((D m-1)*(a-b))|≤_ ∧ _
  rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (by omega : 0≤D m+1),
    abs_of_nonneg (by omega : 0≤D m-1),abs_of_nonneg (by positivity : 0≤(i:ℤ)+1)]
  have h₁ := mul_le_mul (show D m+1≤2*D m by omega) hmx (abs_nonneg _) (by omega)
  have h₂ := mul_le_mul (show D m-1≤D m by omega) hmy (abs_nonneg _) (by omega)
  have hr₂ : (i:ℤ)+1≤2*(m:ℤ)^2 := by nlinarith
  have hy := mul_le_mul hr₂ h₂ (by positivity) (by positivity)
  refine ⟨h₁.trans ?_,hy.trans ?_,by omega,?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left hLo (by omega : 0≤4*D m)]
  · have h₃ := pow_le_pow_left₀ (Int.natCast_nonneg m) hL 3
    nlinarith [mul_le_mul_of_nonneg_left h₃ (by omega : 0≤4*D m),
      mul_nonneg (show 0≤D m by omega) (pow_nonneg (Int.natCast_nonneg m) 3)]
  · nlinarith [mul_le_mul_of_nonneg_left (one_le_pow₀ hlo (n:=3)) (by omega : 0≤4*D m)]

end GeometricHamiltonian.BinaryReduction
