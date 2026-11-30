import GluonHardness.Interpolation
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Basic.Real.Basic

namespace Color

open scoped Matrix

variable {K : Type*} [Field K]

/-- Algebraic reconstruction from moments at positive powers. This formula
uses field operations; this file makes no machine-time claim. -/
noncomputable def recoverPositiveMoments {n : ℕ} (f y : Fin n → K) : Fin n → K :=
  fun j => ((Matrix.vandermonde f).transpose⁻¹ *ᵥ y) j / f j

/-- The explicit inverse-Vandermonde formula recovers every coefficient. -/
theorem recoverPositiveMoments_correct {n : ℕ} (f c : Fin n → K)
    (hf : Function.Injective f) (hn : ∀ j, f j ≠ 0) :
    recoverPositiveMoments f (fun i => ∑ j : Fin n, c j * f j ^ ((i : ℕ) + 1)) = c := by
  classical
  let V := (Matrix.vandermonde f).transpose
  have hd : IsUnit V.det := by
    apply isUnit_iff_ne_zero.mpr
    simpa [V, Matrix.det_transpose] using Matrix.det_vandermonde_ne_zero_iff.mpr hf
  have hm : (fun i : Fin n => ∑ j : Fin n, c j * f j ^ ((i : ℕ) + 1)) =
      V *ᵥ (fun j => c j * f j) := by
    funext i
    simp only [V, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Matrix.vandermonde_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [pow_succ]
    ring
  unfold recoverPositiveMoments
  rw [hm]
  change (fun j => (V⁻¹ *ᵥ (V *ᵥ (fun j => c j * f j))) j / f j) = c
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul V hd, Matrix.one_mulVec]
  funext j
  exact mul_div_cancel_right₀ (c j) (hn j)

#print axioms recoverPositiveMoments_correct

/-- An explicit error bound for the reconstruction formula. Bounding the
inverse entries themselves and their bit costs remains a separate task. -/
theorem recoverPositiveMoments_error {n : ℕ} (f y z : Fin n → ℝ)
    (δ : ℝ) (he : ∀ i, |y i - z i| ≤ δ) (j : Fin n) :
    |recoverPositiveMoments f y j - recoverPositiveMoments f z j| ≤
      ((∑ i : Fin n, |((Matrix.vandermonde f).transpose⁻¹) j i|) * δ) / |f j| := by
  classical
  let A := (Matrix.vandermonde f).transpose⁻¹
  have hs : |(A *ᵥ y) j - (A *ᵥ z) j| ≤
      (∑ i : Fin n, |A j i|) * δ := by
    rw [← Pi.sub_apply, ← Matrix.mulVec_sub]
    change |∑ i : Fin n, A j i * (y i - z i)| ≤ _
    calc
      _ ≤ ∑ i : Fin n, |A j i * (y i - z i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin n, |A j i| * δ := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (he i) (abs_nonneg _)
      _ = _ := (Finset.sum_mul _ _ _).symm
  unfold recoverPositiveMoments
  rw [← sub_div, abs_div]
  exact div_le_div_of_nonneg_right hs (abs_nonneg _)

#print axioms recoverPositiveMoments_error
end Color
