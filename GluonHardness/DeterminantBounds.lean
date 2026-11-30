import GluonHardness.InterpolationRecovery
import Mathlib.Data.Fintype.Perm

namespace Color

/-- A conservative Leibniz bound, suitable for bit-size estimates. -/
theorem abs_det_le_factorial {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ) (hA : ∀ i j, |A i j| ≤ B) :
    |A.det| ≤ (n.factorial : ℝ) * B^n := by
  classical
  rw [Matrix.det_apply']
  calc
    _ ≤ ∑ σ : Equiv.Perm (Fin n),
        |((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin n, A (σ i) i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), B^n := by
      apply Finset.sum_le_sum
      intro σ _
      have hs : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
        exact_mod_cast Equiv.Perm.sign_abs σ
      rw [abs_mul, hs, one_mul, Finset.abs_prod]
      calc
        _ ≤ ∏ _i : Fin n, B := Finset.prod_le_prod₀
          (fun i _ => abs_nonneg _) (fun i _ => hA (σ i) i)
        _ = B^n := by simp
    _ = _ := by simp [Fintype.card_perm]

/-- Cofactors inherit a determinant bound when the entry bound is at least one. -/
theorem abs_adjugate_le_factorial {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ) (hB : 1 ≤ B) (hA : ∀ i j, |A i j| ≤ B) (i j : Fin n) :
    |A.adjugate i j| ≤ (n.factorial : ℝ) * B^n := by
  classical
  rw [Matrix.adjugate_apply]
  apply abs_det_le_factorial _ B
  intro k l
  by_cases h : k = j
  · subst k
    simp only [Matrix.updateRow_self]
    by_cases hl : l = i
    · subst l
      simpa using hB
    · simp [hl, le_trans (by norm_num : (0:ℝ) ≤ 1) hB]
  · rw [Matrix.updateRow_ne h]
    exact hA k l

#print axioms abs_det_le_factorial
#print axioms abs_adjugate_le_factorial

/-- Integer nonsingularity gives a determinant gap of at least one. -/
theorem integer_det_gap {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hd : A.det ≠ 0) : (1 : ℝ) ≤ |(A.map (fun z => (z : ℝ))).det| := by
  rw [← Int.cast_det]
  have h : (1 : ℤ) ≤ |A.det| := by
    have hp := abs_pos.mpr hd
    omega
  exact_mod_cast h

/-- A concrete inverse-entry bound, with the determinant gap explicit. -/
theorem abs_inverse_le_factorial {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ) (hB : 1 ≤ B) (hA : ∀ i j, |A i j| ≤ B)
    (hd : 1 ≤ |A.det|) (i j : Fin n) :
    |A⁻¹ i j| ≤ (n.factorial : ℝ) * B^n := by
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv,
    abs_mul, abs_inv]
  have hi : |A.det|⁻¹ ≤ 1 := (inv_le_one₀ (lt_of_lt_of_le (by norm_num) hd)).mpr hd
  calc
    _ ≤ 1 * |A.adjugate i j| := mul_le_mul_of_nonneg_right hi (abs_nonneg _)
    _ ≤ _ := by simpa using abs_adjugate_le_factorial A B hB hA i j

#print axioms integer_det_gap
#print axioms abs_inverse_le_factorial
end Color
