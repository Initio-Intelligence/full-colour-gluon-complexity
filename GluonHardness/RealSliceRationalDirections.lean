import GluonHardness.RealSliceBounds

/-! Bounded rational four-vector numerators for the actual real-slice directions. -/
noncomputable section
namespace Color.RealSliceRationalDirections
open RealSliceBounds RealSliceCoordinates RealSliceCurrent SoftCurrentKernel SeedAngularCurrent

def numerator (a b : ℤ) : Fin 4 → ℤ := ![4+a^2+b^2,4*a,4*b,4-a^2-b^2]

theorem direction_formula (z : ℂ) (a b : ℤ)
    (ha : z.re = (a : ℝ)/2) (hb : z.im = (b : ℝ)/2) (μ : Fin 4) :
    direction z (star z) μ = (numerator a b μ : ℂ)/4 := by
  rw [real_direction, ha, hb]
  fin_cases μ <;> simp [PolarizationKernel.stereographicDirection, PolarizationKernel.energy,
    numerator, Complex.ofReal_div] <;> ring

theorem numerator_bound (a b : ℤ) (g : ℕ)
    (ha : |a| ≤ (2 : ℤ)^g) (hb : |b| ≤ (2 : ℤ)^g) (μ : Fin 4) :
    |numerator a b μ| ≤ (2 : ℤ)^(2*g+3) := by
  have hP : (1 : ℤ) ≤ 2^g := one_le_pow₀ (by norm_num)
  have ha' := abs_le.mp ha
  have hb' := abs_le.mp hb
  have hAA : a^2 ≤ ((2 : ℤ)^g)^2 := by nlinarith
  have hBB : b^2 ≤ ((2 : ℤ)^g)^2 := by nlinarith
  have hpow : (2 : ℤ)^(2*g+3) = 8*((2 : ℤ)^g)^2 := by
    rw [pow_add, show 2*g = g*2 by omega, pow_mul]
    norm_num
    ring
  rw [hpow]
  fin_cases μ <;> simp [numerator]
  all_goals first | nlinarith [sq_nonneg a,sq_nonneg b] | (apply abs_le.mpr; constructor <;> nlinarith [sq_nonneg a,sq_nonneg b])

theorem seed_rational_direction (parentZ parentW : ∀ k : ℕ, Fin 4 ⊕ Fin k)
    (n j J s B : ℕ) (hj : j ≤ J) (hs : s ≤ B) (i : Fin 4 ⊕ ℕ) (hi : labelHeight i ≤ n) :
    ∃ v : Fin 4 → ℤ,
      (∀ μ, direction ((Zpath hardZ hardW parentZ parentW j i).eval (s : ℂ))
        ((Wpath hardZ hardW parentZ parentW j i).eval (s : ℂ)) μ = (v μ : ℂ)/4) ∧
      ∀ μ, |v μ| ≤ (2 : ℤ)^(2*coordinateGuard n J B+3) := by
  obtain ⟨a,b,ha,hb,hA,hB⟩ := seed_coordinate_height parentZ parentW n j J s B hj hs i hi
  refine ⟨numerator a b,?_,fun μ => numerator_bound a b _ hA hB μ⟩
  intro μ
  rw [show (s : ℂ) = ((s : ℝ) : ℂ) by simp, path_real_slice]
  exact direction_formula _ a b (by simpa using ha) (by simpa using hb) μ

#print axioms seed_rational_direction
end Color.RealSliceRationalDirections
