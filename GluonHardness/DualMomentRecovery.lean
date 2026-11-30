import GluonHardness.InterpolationRecovery
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.LinearAlgebra.Lagrange

namespace Color
open scoped BigOperators Matrix
open Polynomial
variable {K : Type*} [Field K]

/-- Every supplied moment vector, including noisy data, is the moment vector
of its inverse-Vandermonde coefficients. -/
theorem moments_recoverPositiveMoments {n : ℕ} (f y : Fin n → K)
    (hf : Function.Injective f) (hn : ∀ j, f j ≠ 0) :
    (fun i : Fin n => ∑ j : Fin n, recoverPositiveMoments f y j * f j ^ ((i : ℕ)+1)) = y := by
  classical
  let V := (Matrix.vandermonde f).transpose
  have hd : IsUnit V.det := by
    apply isUnit_iff_ne_zero.mpr
    simpa [V, Matrix.det_transpose] using Matrix.det_vandermonde_ne_zero_iff.mpr hf
  have hm : (fun i : Fin n => ∑ j : Fin n,
      recoverPositiveMoments f y j * f j ^ ((i : ℕ)+1)) = V *ᵥ (V⁻¹ *ᵥ y) := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply, V,
      recoverPositiveMoments]
    apply Finset.sum_congr rfl
    intro j _
    rw [pow_succ]
    field_simp [hn j]
  rw [hm, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv V hd, Matrix.one_mulVec]

/-- A polynomial with prescribed values at the spectral nodes implements the
selected inverse-moment functional on arbitrary supplied data. -/
theorem dual_moment_recovery {n : ℕ} (f y w : Fin n → K)
    (hf : Function.Injective f) (hn : ∀ j, f j ≠ 0)
    (p : K[X]) (hp : p.natDegree < n)
    (he : ∀ j, p.eval (f j)=w j/f j) :
    (∑ i : Fin n, p.coeff i * y i) =
      ∑ j : Fin n, w j * recoverPositiveMoments f y j := by
  classical
  have hm := moments_recoverPositiveMoments f y hf hn
  calc
    _ = ∑ i : Fin n, p.coeff i *
        ∑ j : Fin n, recoverPositiveMoments f y j * f j ^ ((i : ℕ)+1) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [congrFun hm i]
    _ = ∑ j : Fin n, recoverPositiveMoments f y j * f j *
        (∑ i : Fin n, p.coeff i * f j ^ (i : ℕ)) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      rw [pow_succ]
      ring
    _ = ∑ j : Fin n, w j * recoverPositiveMoments f y j := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Fin.sum_univ_eq_sum_range (fun i => p.coeff i * f j ^ i), ← Polynomial.eval_eq_sum_range' hp, he j]
      field_simp [hn j]

#print axioms moments_recoverPositiveMoments
#print axioms dual_moment_recovery

/-- Concrete Lagrange choice of the dual polynomial, with no exact-sample
premise. The nonempty condition only handles natDegree of the zero polynomial. -/
theorem dual_interpolated_moment_recovery {n : ℕ} (hpos : 0<n) (f y w : Fin n → K)
    (hf : Function.Injective f) (hn : ∀ j, f j ≠ 0) :
    (∑ i : Fin n, (Lagrange.interpolate Finset.univ f (fun j => w j/f j)).coeff i*y i)=
      ∑ j : Fin n, w j*recoverPositiveMoments f y j := by
  classical
  apply dual_moment_recovery f y w hf hn
  · have hd := Lagrange.degree_interpolate_lt (s := Finset.univ) (fun j => w j/f j) hf.injOn
    simp only [Finset.card_univ,Fintype.card_fin] at hd
    by_cases hz : Lagrange.interpolate Finset.univ f (fun j => w j/f j)=0
    · simpa [hz] using hpos
    · exact (Polynomial.natDegree_lt_iff_degree_lt hz).mpr hd
  · intro j
    exact Lagrange.eval_interpolate_at_node _ hf.injOn (Finset.mem_univ j)

#print axioms dual_interpolated_moment_recovery
end Color
