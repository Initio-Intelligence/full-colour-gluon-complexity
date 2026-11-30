import GluonHardness.CurrentInterpolation

/-! Coefficient conditioning of Lagrange interpolation at separated bounded nodes. -/
noncomputable section
set_option maxHeartbeats 2000000
namespace CurrentInterpolationError
open Polynomial
open scoped BigOperators

theorem scalar_bound (v w b c : ℂ) (M B : ℝ) (hM : 0 ≤ M)
    (hv : ‖v‖ ≤ B) (hw : ‖w‖ ≤ B) (hb : ‖b‖ ≤ M) (hc : ‖c‖ ≤ 1) :
    ‖c‖ * ‖v-b*w‖ ≤ (1+M)*B := by
  have hbw : ‖b*w‖ ≤ M*B := by
    rw [norm_mul]
    exact mul_le_mul hb hw (norm_nonneg w) hM
  have hs : ‖v-b*w‖ ≤ B+M*B :=
    (norm_sub_le v (b*w)).trans (add_le_add hv hbw)
  calc
    _ ≤ 1 * ‖v-b*w‖ := mul_le_mul_of_nonneg_right hc (norm_nonneg _)
    _ ≤ 1 * (B+M*B) := mul_le_mul_of_nonneg_left hs zero_le_one
    _ = (1+M)*B := by ring

theorem linear_factor_bound (a b : ℂ) (P : ℂ[X]) (M B : ℝ)
    (hM : 0 ≤ M) (hB : 0 ≤ B) (hb : ‖b‖ ≤ M) (hi : ‖(a-b)⁻¹‖ ≤ 1)
    (hP : ∀ n, ‖P.coeff n‖ ≤ B) (n : ℕ) :
    ‖(Lagrange.basisDivisor a b * P).coeff n‖ ≤ (1+M)*B := by
  have he : Lagrange.basisDivisor a b * P = C (a-b)⁻¹ * (Polynomial.X*P-C b*P) := by
    rw [Lagrange.basisDivisor, mul_assoc, sub_mul]
  cases n with
  | zero =>
    rw [he, coeff_C_mul, coeff_sub, coeff_X_mul_zero, coeff_C_mul, norm_mul]
    exact scalar_bound 0 (P.coeff 0) b ((a-b)⁻¹) M B hM
      (by simpa only [norm_zero] using hB) (hP 0) hb hi
  | succ n =>
    rw [he, coeff_C_mul, coeff_sub, coeff_X_mul, coeff_C_mul, norm_mul]
    exact scalar_bound (P.coeff n) (P.coeff (n+1)) b ((a-b)⁻¹) M B hM (hP n) (hP (n+1)) hb hi

theorem product_factor_bound {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (a : ℂ) (b : ι → ℂ) (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ i ∈ s, ‖b i‖ ≤ M) (hi : ∀ i ∈ s, ‖(a-b i)⁻¹‖ ≤ 1) (n : ℕ) :
    ‖(∏ i ∈ s, Lagrange.basisDivisor a (b i)).coeff n‖ ≤ (1+M)^s.card := by
  induction s using Finset.induction_on generalizing n with
  | empty => simp [coeff_one]; split_ifs <;> norm_num
  | @insert i s his ih =>
    rw [Finset.prod_insert his, Finset.card_insert_of_notMem his, pow_succ]
    have hb' : ∀ j ∈ s, ‖b j‖ ≤ M := fun j hj => hb j (Finset.mem_insert_of_mem hj)
    have hi' : ∀ j ∈ s, ‖(a-b j)⁻¹‖ ≤ 1 := fun j hj => hi j (Finset.mem_insert_of_mem hj)
    have ht := linear_factor_bound a (b i) (∏ j ∈ s, Lagrange.basisDivisor a (b j))
      M ((1+M)^s.card) hM (by positivity) (hb i (Finset.mem_insert_self i s))
      (hi i (Finset.mem_insert_self i s)) (fun k => ih hb' hi' k) n
    simpa only [mul_comm] using ht

theorem basis_coefficient_bound {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (v : ι → ℂ) (i : ι) (M : ℝ) (hM : 0 ≤ M)
    (hv : ∀ j ∈ s, ‖v j‖ ≤ M)
    (hsep : ∀ j ∈ s, j ≠ i → ‖(v i-v j)⁻¹‖ ≤ 1) (n : ℕ) :
    ‖(Lagrange.basis s v i).coeff n‖ ≤ (1+M)^s.card := by
  have ht := product_factor_bound (s.erase i) (v i) v M hM
    (fun j hj => hv j (Finset.mem_erase.mp hj).2)
    (fun j hj => hsep j (Finset.mem_erase.mp hj).2 (Finset.mem_erase.mp hj).1) n
  exact ht.trans (pow_le_pow_right₀ (by linarith) (Finset.card_erase_le))

theorem interpolated_coefficient_bound {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (v values : ι → ℂ) (M ε : ℝ) (hM : 0 ≤ M) (hε : 0 ≤ ε)
    (hv : ∀ j ∈ s, ‖v j‖ ≤ M)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, j ≠ i → ‖(v i-v j)⁻¹‖ ≤ 1)
    (he : ∀ i ∈ s, ‖values i‖ ≤ ε) (n : ℕ) :
    ‖(Lagrange.interpolate s v values).coeff n‖ ≤ s.card*ε*(1+M)^s.card := by
  rw [Lagrange.interpolate_apply, finsetSum_coeff]
  calc
    _ ≤ ∑ i ∈ s, ‖(C (values i) * Lagrange.basis s v i).coeff n‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ s, ε*(1+M)^s.card := by
      apply Finset.sum_le_sum
      intro i hi
      rw [coeff_C_mul, norm_mul]
      exact mul_le_mul (he i hi) (basis_coefficient_bound s v i M hM hv (hsep i hi) n)
        (norm_nonneg _) hε
    _ = s.card*ε*(1+M)^s.card := by simp [mul_assoc]

theorem interpolation_coefficient_error {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (v values exactValues : ι → ℂ) (M ε : ℝ) (hM : 0 ≤ M) (hε : 0 ≤ ε)
    (hv : ∀ j ∈ s, ‖v j‖ ≤ M)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, j ≠ i → ‖(v i-v j)⁻¹‖ ≤ 1)
    (he : ∀ i ∈ s, ‖values i-exactValues i‖ ≤ ε) (n : ℕ) :
    ‖(Lagrange.interpolate s v values).coeff n -
      (Lagrange.interpolate s v exactValues).coeff n‖ ≤ s.card*ε*(1+M)^s.card := by
  rw [← coeff_sub, ← map_sub]
  exact interpolated_coefficient_bound s v (values-exactValues) M ε hM hε hv hsep he n

theorem natural_node_spacing (a b : ℕ) (hab : a ≠ b) :
    ‖((a : ℂ)-(b : ℂ))⁻¹‖ ≤ 1 := by
  have hn : (a : ℤ)-(b : ℤ) ≠ 0 := by
    apply sub_ne_zero.mpr
    exact_mod_cast hab
  have hi := Int.one_le_abs hn
  have hr : (1 : ℝ) ≤ |(((a : ℤ)-(b : ℤ) : ℤ) : ℝ)| := by exact_mod_cast hi
  have hg : (1 : ℝ) ≤ ‖(a : ℂ)-(b : ℂ)‖ := by
    have he : (a : ℂ)-(b : ℂ) = (((a : ℤ)-(b : ℤ) : ℤ) : ℂ) := by push_cast; rfl
    rw [he, Complex.norm_intCast]
    exact hr
  rw [norm_inv]
  exact inv_le_one_of_one_le₀ hg

theorem weighted_reconstruction_error {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (v weights values exactValues : ι → ℂ) (scale : ℂ) (M H ε S : ℝ)
    (hM : 0 ≤ M) (hH : 0 ≤ H) (hε : 0 ≤ ε) (hS : 0 ≤ S)
    (hv : ∀ j ∈ s, ‖v j‖ ≤ M)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, j ≠ i → ‖(v i-v j)⁻¹‖ ≤ 1)
    (hw : ∀ i ∈ s, ‖weights i‖ ≤ H) (he : ∀ i ∈ s, ‖values i-exactValues i‖ ≤ ε)
    (hc : ‖scale‖ ≤ S) (n : ℕ) :
    ‖scale * (Lagrange.interpolate s v (fun i => weights i*values i)).coeff n -
      scale * (Lagrange.interpolate s v (fun i => weights i*exactValues i)).coeff n‖ ≤
        S*(s.card*(H*ε)*(1+M)^s.card) := by
  have herr : ∀ i ∈ s, ‖weights i*values i-weights i*exactValues i‖ ≤ H*ε := by
    intro i hi
    rw [← mul_sub, norm_mul]
    exact mul_le_mul (hw i hi) (he i hi) (norm_nonneg _) hH
  have ht := interpolation_coefficient_error s v
    (fun i => weights i*values i) (fun i => weights i*exactValues i)
    M (H*ε) hM (mul_nonneg hH hε) hv hsep herr n
  rw [← mul_sub, norm_mul]
  exact mul_le_mul hc ht (norm_nonneg _) hS

#print axioms linear_factor_bound
#print axioms product_factor_bound
#print axioms interpolation_coefficient_error
#print axioms natural_node_spacing
#print axioms weighted_reconstruction_error
end CurrentInterpolationError
