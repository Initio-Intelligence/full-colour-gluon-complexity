import GluonHardness.CurrentDenominatorBounds
import GluonHardness.PolarizationKernel

/-! An explicit affine real-slice path through arbitrary independent chiral coordinates. -/
noncomputable section
namespace Color.RealSliceCoordinates
open Polynomial SoftCurrentKernel

def path (z w : ℂ) : ℂ[X] := C ((z+star w)/2) + C ((z-star w)/(2*Complex.I))*Polynomial.X

theorem path_degree (z w : ℂ) : (path z w).natDegree ≤ 1 := by
  unfold path
  apply natDegree_add_le_of_degree_le
  · simp
  · exact natDegree_mul_le_of_le (show (C ((z-star w)/(2*Complex.I))).natDegree ≤ 0 by simp)
      (show (Polynomial.X : ℂ[X]).natDegree ≤ 1 by simp)

theorem path_at_I (z w : ℂ) : (path z w).eval Complex.I = z := by
  simp only [path, eval_add, eval_C, eval_mul, eval_X]
  field_simp
  ring

theorem path_real_conjugate (z w : ℂ) (s : ℝ) :
    (path w z).eval (s : ℂ) = star ((path z w).eval (s : ℂ)) := by
  simp only [path, eval_add, eval_C, eval_mul, eval_X, star_add, star_div₀,
    star_mul, star_sub, star_ofNat, Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
  have hww : (starRingEnd ℂ) ((starRingEnd ℂ) w) = w := star_star w
  rw [hww]
  field_simp
  ring

theorem path_constant (z : ℂ) : path z (star z) = C z := by
  simp [path]

theorem seed_Z_constant (i : Fin 4) :
    path (SeedAngularCurrent.hardZ i) (SeedAngularCurrent.hardW i) = C (SeedAngularCurrent.hardZ i) :=
  path_constant _

theorem seed_W_constant (i : Fin 4) :
    path (SeedAngularCurrent.hardW i) (SeedAngularCurrent.hardZ i) = C (SeedAngularCurrent.hardW i) := by
  have h : SeedAngularCurrent.hardZ i = star (SeedAngularCurrent.hardW i) := by
    simp [SeedAngularCurrent.hardW]
  rw [h]
  exact path_constant _

theorem difference_at_I (z w z' w' : ℂ) :
    (path z w-path z' w').eval Complex.I = z-z' := by
  rw [eval_sub, path_at_I, path_at_I]

theorem difference_nonzero (z w z' w' : ℂ) (hz : z ≠ z') :
    path z w-path z' w' ≠ 0 := by
  intro he
  have hv := difference_at_I z w z' w'
  rw [he, eval_zero] at hv
  exact hz (sub_eq_zero.mp hv.symm)

theorem real_direction (z : ℂ) :
    direction z (star z) =
      PolarizationKernel.stereographicDirection (z.re : ℂ) (z.im : ℂ) := by
  ext μ
  fin_cases μ <;> apply Complex.ext <;>
    simp [direction, PolarizationKernel.stereographicDirection, PolarizationKernel.energy, ← Complex.ofReal_pow, Complex.mul_re, Complex.mul_im] <;> ring

theorem real_direction_future (z : ℂ) : 0 < (direction z (star z) 0).re := by
  simp [direction, Complex.mul_re]
  nlinarith [sq_nonneg z.re, sq_nonneg z.im]

theorem path_direction_real (z w : ℂ) (s : ℝ) :
    direction ((path z w).eval (s : ℂ)) ((path w z).eval (s : ℂ)) =
      PolarizationKernel.stereographicDirection (((path z w).eval (s : ℂ)).re : ℂ)
        (((path z w).eval (s : ℂ)).im : ℂ) := by
  rw [path_real_conjugate z w s, real_direction]

theorem path_direction_future (z w : ℂ) (s : ℝ) :
    0 < (direction ((path z w).eval (s : ℂ)) ((path w z).eval (s : ℂ)) 0).re := by
  rw [path_real_conjugate z w s]
  exact real_direction_future _

#print axioms path_at_I
#print axioms path_real_conjugate
#print axioms path_direction_real
#print axioms path_direction_future
end Color.RealSliceCoordinates
