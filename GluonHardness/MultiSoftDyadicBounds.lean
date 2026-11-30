import GluonHardness.MultiSoftUnitBounds

/-! Explicit polynomial bit guards for the actual channel-unit neighborhood. -/
noncomputable section
namespace Color.MultiSoftDyadicBounds
open MultiSoftCoefficientBound MultiSoftUnitBounds

theorem dyadic_add {a b : ℝ} (r s : ℕ) (ha : a ≤ 2^r) (hb : b ≤ 2^s) :
    a+b ≤ 2^(r+s+1) := by
  have hr : (2 : ℝ)^r ≤ 2^(r+s) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hs : (2 : ℝ)^s ≤ 2^(r+s) := pow_le_pow_right₀ (by norm_num) (by omega)
  rw [pow_succ]
  linarith

theorem dyadic_mul {a b : ℝ} (r s : ℕ) (ha : a ≤ 2^r) (hb : b ≤ 2^s)
    (hb0 : 0 ≤ b) : a*b ≤ 2^(r+s) := by
  rw [pow_add]
  exact mul_le_mul ha hb hb0 (by positivity)

theorem nat_dyadic (n : ℕ) : (n : ℝ) ≤ 2^n := by
  exact_mod_cast (Nat.lt_two_pow_self (n := n)).le

theorem q_dyadic (m g : ℕ) : qBound m (2^g) ≤ (2 : ℝ)^(m+g+3) := by
  have h := dyadic_add 2 (m+g) (by norm_num : (2 : ℝ) ≤ 2^2)
    (dyadic_mul m g (nat_dyadic m) le_rfl (by positivity))
  simpa [qBound,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using h

theorem r_dyadic (m g : ℕ) : rBound m (2^g) ≤ (2 : ℝ)^(2*m+g+12) := by
  have h1 := dyadic_mul 8 (m+1) (by norm_num : (8 : ℝ) ≤ 2^8)
    (show (m : ℝ)+1 ≤ 2^(m+1) by exact_mod_cast (Nat.lt_two_pow_self (n := m+1)).le)
    (by positivity)
  have h := dyadic_mul (8+(m+1)) (m+g+3) h1 (q_dyadic m g)
    (by unfold qBound; positivity)
  convert h using 1
  · rfl
  · congr 1
    omega

theorem first_dyadic (m g : ℕ) : firstBound m (2^g) ≤ (2 : ℝ)^(4*m+2*g+11) := by
  have h1 := dyadic_mul 4 (2*m+1) (by norm_num : (4 : ℝ) ≤ 2^4)
    (show 2*(m : ℝ)+1 ≤ 2^(2*m+1) by exact_mod_cast (Nat.lt_two_pow_self (n := 2*m+1)).le)
    (by positivity)
  have hq : (qBound m (2^g))^2 ≤ (2 : ℝ)^((m+g+3)*2) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by unfold qBound; positivity) (q_dyadic m g) 2
  have h := dyadic_mul (4+(2*m+1)) ((m+g+3)*2) h1 hq (sq_nonneg _)
  convert h using 1
  · rfl
  · congr 1
    omega

theorem momentum_dyadic (m g : ℕ) : momentumBound m (2^g) ≤ (2 : ℝ)^(11*m+6*g+42) := by
  have hq0 : 0 ≤ qBound m (2^g) := by unfold qBound; positivity
  have hr0 : 0 ≤ rBound m (2^g) := by unfold rBound qBound; positivity
  have ht1 := dyadic_mul (2*m+1) (m+g+3)
    (show 2*(m : ℝ)+1 ≤ 2^(2*m+1) by exact_mod_cast (Nat.lt_two_pow_self (n := 2*m+1)).le)
    (q_dyadic m g) hq0
  have ht2 := dyadic_mul ((2*m+1)+(m+g+3)) (2*m+g+12) ht1 (r_dyadic m g) hr0
  have ht : (2*(m : ℝ)+1)*qBound m (2^g)*rBound m (2^g) ≤ 2^(5*m+2*g+16) := by
    convert ht2 using 1
    congr 1
    omega
  have hs1 := dyadic_add g 0 (le_rfl : (2 : ℝ)^g ≤ 2^g) (by norm_num : (1 : ℝ) ≤ 2^0)
  have hs2 := dyadic_mul (2*m+g+12) (g+0+1) (r_dyadic m g) hs1 (by positivity)
  have hs : rBound m (2^g)*((2 : ℝ)^g+1) ≤ 2^(2*m+2*g+13) := by
    convert hs2 using 1
    congr 1
    omega
  have h := dyadic_add ((4*m+2*g+11)+(5*m+2*g+16)+1) (2*m+2*g+13)
    (dyadic_add _ _ (first_dyadic m g) ht) hs
  convert h using 1
  · rfl
  · congr 1
    omega

theorem channel_dyadic (m g : ℕ) : channelBound m (2^g) ≤ (2 : ℝ)^(28*m+12*g+97) := by
  have hmb0 : 0 ≤ momentumBound m (2^g) := by unfold momentumBound firstBound rBound qBound; positivity
  have h1 := dyadic_mul (m+4) (11*m+6*g+42)
    (show (m : ℝ)+4 ≤ 2^(m+4) by exact_mod_cast (Nat.lt_two_pow_self (n := m+4)).le)
    (momentum_dyadic m g) hmb0
  have h2 : (((m : ℝ)+4)*momentumBound m (2^g))^2 ≤
      (2 : ℝ)^(((m+4)+(11*m+6*g+42))*2) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) h1 2
  have h3 := dyadic_mul 4 (4*m+1) (by norm_num : (4 : ℝ) ≤ 2^4)
    (show 4*(m : ℝ)+1 ≤ 2^(4*m+1) by exact_mod_cast (Nat.lt_two_pow_self (n := 4*m+1)).le)
    (by positivity)
  have h := dyadic_mul (4+(4*m+1)) (((m+4)+(11*m+6*g+42))*2) h3 h2 (sq_nonneg _)
  convert h using 1
  · rfl
  · congr 1
    omega

def variationGuard (m g : ℕ) : ℕ := 32*m+12*g+98

theorem variation_dyadic (m g : ℕ) : variationScale m (2^g) ≤ (2 : ℝ)^variationGuard m g := by
  have h := dyadic_mul (4*m+1) (28*m+12*g+97)
    (show 4*(m : ℝ)+1 ≤ 2^(4*m+1) by exact_mod_cast (Nat.lt_two_pow_self (n := 4*m+1)).le)
    (channel_dyadic m g) (by unfold channelBound; positivity)
  change (4*(m : ℝ)+1)*channelBound m (2^g) ≤ (2 : ℝ)^(32*m+12*g+98)
  have he : (4*m+1)+(28*m+12*g+97) = 32*m+12*g+98 := by omega
  rw [he] at h
  exact h

theorem dyadic_product_tail (B : ℝ) (G r k : ℕ) (hB : B ≤ 2^G) (hk : G+r ≤ k) :
    B*(1/2 : ℝ)^k ≤ (1/2 : ℝ)^r := by
  have hpow : (1/2 : ℝ)^k ≤ (1/2 : ℝ)^(G+r) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
  calc
    _ ≤ (2 : ℝ)^G*(1/2 : ℝ)^(G+r) := mul_le_mul hB hpow (by positivity) (by positivity)
    _ = _ := by rw [pow_add,← mul_assoc,← mul_pow]; norm_num

theorem dyadic_radius (m g k : ℕ) (hk : variationGuard m g+9 ≤ k) :
    variationScale m (2^g)*(1/2 : ℝ)^k ≤ 1/512 := by
  have h := dyadic_product_tail _ (variationGuard m g) 9 k (variation_dyadic m g) hk
  norm_num at h ⊢
  exact h

theorem dyadic_unit_bounds {m : ℕ} (q : Fin m → FourGluonSeed.R4) (g : ℕ)
    (hq : ∀ i μ, |q i μ| ≤ (2 : ℝ)^g)
    (hqi : ∀ i μ, ∃ z : ℤ, (4 : ℝ)*q i μ = (z : ℝ))
    (S : Finset (Fin 4 ⊕ Fin m)) (U : Polynomial ℝ) (d : ℕ)
    (h : MultiSoftPolynomial.channelNumerator q S = Polynomial.X^d*U) (h0 : U.eval 0 ≠ 0)
    (L k : ℕ) (hk : L+variationGuard m g+17 ≤ k) :
    (1/512 : ℝ) ≤ |U.eval ((1/2 : ℝ)^k)| ∧ |(U.eval ((1/2 : ℝ)^k))⁻¹| ≤ 512 ∧
      |(U.eval ((1/2 : ℝ)^k))⁻¹-(U.eval 0)⁻¹| ≤ (1/2 : ℝ)^L := by
  have ht : |(1/2 : ℝ)^k| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have hs : variationScale m (2^g)*|(1/2 : ℝ)^k| ≤ 1/512 := by
    rw [abs_of_nonneg (by positivity)]
    exact dyadic_radius m g k (by omega)
  obtain ⟨hl,hi,he⟩ := channel_unit_bounds q (2^g) (by positivity) hq hqi S U d h h0
    ((1/2 : ℝ)^k) ht hs
  refine ⟨hl,hi,he.trans ?_⟩
  rw [abs_of_nonneg (by positivity)]
  have hv0 : 0 ≤ variationScale m (2^g) := by
    unfold variationScale channelBound
    positivity
  have hb := dyadic_mul 17 (variationGuard m g) (by norm_num : (131072 : ℝ) ≤ 2^17)
    (variation_dyadic m g) hv0
  exact dyadic_product_tail _ (17+variationGuard m g) L k hb (by omega)

#print axioms channel_dyadic
#print axioms variation_dyadic
#print axioms dyadic_radius
#print axioms dyadic_unit_bounds
end Color.MultiSoftDyadicBounds
