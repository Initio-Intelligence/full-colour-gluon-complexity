import GluonHardness.DeterminantBounds

namespace Color

/-- Integer Vandermonde bases give an explicit inverse-entry bound. -/
theorem natural_vandermonde_inverse_bound {n : ℕ} (f : Fin n → ℕ)
    (hf : Function.Injective f) (B : ℝ) (hB : 1 ≤ B)
    (hb : ∀ i, (f i : ℝ) ≤ B) (i j : Fin n) :
    |((Matrix.vandermonde (fun i => (f i : ℝ))).transpose⁻¹) i j| ≤
      (n.factorial : ℝ) * B^(n*n) := by
  classical
  let A := (Matrix.vandermonde (fun i => (f i : ℝ))).transpose
  let Z := (Matrix.vandermonde (fun i => (f i : ℤ))).transpose
  have hz : Z.det ≠ 0 := by
    rw [Matrix.det_transpose]
    apply Matrix.det_vandermonde_ne_zero_iff.mpr
    intro i j hij
    apply hf
    change (f i : ℤ) = (f j : ℤ) at hij
    exact_mod_cast hij
  have hmap : Z.map (fun z => (z : ℝ)) = A := by
    ext i j
    simp [Z, A, Matrix.transpose_apply, Matrix.vandermonde_apply]
  have hd : 1 ≤ |A.det| := by simpa only [hmap] using integer_det_gap Z hz
  have he : ∀ i j, |A i j| ≤ B^n := by
    intro i j
    simp only [A, Matrix.transpose_apply, Matrix.vandermonde_apply, abs_pow]
    rw [abs_of_nonneg (Nat.cast_nonneg (f j) : (0 : ℝ) ≤ (f j : ℝ))]
    calc
      _ ≤ B ^ i.val := pow_le_pow_left₀ (Nat.cast_nonneg _) (hb j) _
      _ ≤ B ^ n := pow_le_pow_right₀ hB (Nat.le_of_lt i.isLt)
  have hbn : 1 ≤ B^n := one_le_pow₀ hB
  simpa only [A, ← pow_mul] using abs_inverse_le_factorial A (B^n) hbn he hd i j

/-- Positive integral bases permit a fully numerical perturbation estimate.
This is a precision bound, not a runtime theorem. -/
theorem natural_moment_recovery_error {n : ℕ} (f : Fin n → ℕ)
    (hf : Function.Injective f) (hp : ∀ i, 0 < f i)
    (B : ℝ) (hB : 1 ≤ B) (hb : ∀ i, (f i : ℝ) ≤ B)
    (y z : Fin n → ℝ) (δ : ℝ) (hδ : 0 ≤ δ)
    (he : ∀ i, |y i - z i| ≤ δ) (j : Fin n) :
    |recoverPositiveMoments (fun i => (f i : ℝ)) y j -
      recoverPositiveMoments (fun i => (f i : ℝ)) z j| ≤
    (n : ℝ) * (n.factorial : ℝ) * B^(n*n) * δ := by
  have hs : (∑ i : Fin n,
      |((Matrix.vandermonde (fun i => (f i : ℝ))).transpose⁻¹) j i|) ≤
      (n : ℝ) * (n.factorial : ℝ) * B^(n*n) := by
    calc
      _ ≤ ∑ _i : Fin n, (n.factorial : ℝ) * B^(n*n) :=
        Finset.sum_le_sum (fun i _ => natural_vandermonde_inverse_bound f hf B hB hb j i)
      _ = _ := by simp [mul_assoc]
  have hj : (1 : ℝ) ≤ |(f j : ℝ)| := by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast hp j
  calc
    _ ≤ ((∑ i : Fin n,
      |((Matrix.vandermonde (fun i => (f i : ℝ))).transpose⁻¹) j i|) * δ) /
        |(f j : ℝ)| := recoverPositiveMoments_error _ y z δ he j
    _ ≤ (∑ i : Fin n,
      |((Matrix.vandermonde (fun i => (f i : ℝ))).transpose⁻¹) j i|) * δ :=
        div_le_self (mul_nonneg (Finset.sum_nonneg (fun i _ => abs_nonneg _)) hδ) hj
    _ ≤ _ := mul_le_mul_of_nonneg_right hs hδ

#print axioms natural_vandermonde_inverse_bound
#print axioms natural_moment_recovery_error
end Color
