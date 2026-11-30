import GluonHardness.RealSliceCurrent

/-! Exact Gaussian rational coordinates and target denominator lower bounds. -/
noncomputable section
namespace Color.RealSliceGaussian
open Polynomial CurrentGaussianBounds RealSliceCoordinates RealSliceCurrent
open CurrentDenominator CurrentPolynomialEvolution CurrentSelectedDenominator
open scoped BigOperators

theorem gaussian_nat (j : ℕ) : Gaussian (j : ℂ) := ⟨⟨j,by simp⟩,⟨0,by simp⟩⟩

theorem gaussian_pow {z : ℂ} (hz : Gaussian z) (n : ℕ) : Gaussian (z^n) := by
  induction n with
  | zero => simpa using gaussian_one
  | succ n ih => rw [pow_succ]; exact gaussian_mul ih hz

theorem gaussian_eval {P : ℂ[X]} (hP : GaussianPolynomial P) {z : ℂ} (hz : Gaussian z) :
    Gaussian (P.eval z) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_self P.natDegree) z]
  exact gaussian_sum _ _ (fun i _ => gaussian_mul (hP i) (gaussian_pow hz i))

theorem commonDenominator_gaussian {h : ℕ} (hardZ hardW : Fin h → ℂ)
    (parentZ parentW : ∀ k : ℕ, Fin h ⊕ Fin k)
    (hZ : ∀ i, Gaussian (hardZ i)) (hW : ∀ i, Gaussian (hardW i)) (n : ℕ) :
    GaussianPolynomial (CurrentPolynomialEvolution.commonDenominator hardZ hardW parentZ parentW n) := by
  rw [commonDenominator_factor]
  exact gaussian_poly_mul (gaussian_poly_pow gaussian_X _)
    (residualDenominator_gaussian hardZ hardW parentZ parentW hZ hW n)

theorem target_gaussian {h : ℕ} (hard : Fin h → ℂ) (parent : ∀ k : ℕ, Fin h ⊕ Fin k)
    (hh : ∀ i, Gaussian (hard i)) (j : ℕ) (i : Fin h ⊕ ℕ) : Gaussian (target hard parent j i) := by
  cases i with
  | inl i => simpa [target, AngularHierarchy.coordinate] using hh i
  | inr k => exact gaussian_eval (softCoordinate_gaussian hard parent hh k) (gaussian_nat j)

theorem path_twice_identity (z w s : ℂ) :
    2*(path z w).eval s = z+star w + (-Complex.I)*(z-star w)*s := by
  simp only [path, eval_add, eval_C, eval_mul, eval_X]
  field_simp
  ring_nf
  simp only [Complex.I_sq]
  ring

theorem path_half_gaussian {z w : ℂ} (hz : Gaussian z) (hw : Gaussian w) (s : ℕ) :
    Gaussian (2*(path z w).eval (s : ℂ)) := by
  rw [path_twice_identity]
  exact gaussian_add (gaussian_add hz (gaussian_star hw))
    (gaussian_mul (gaussian_mul (gaussian_neg gaussian_I) (gaussian_sub hz (gaussian_star hw)))
      (gaussian_nat s))

theorem path_rational_components {z w : ℂ} (hz : Gaussian z) (hw : Gaussian w) (s : ℕ) :
    ∃ a b : ℤ, ((path z w).eval (s : ℂ)).re = (a : ℝ)/2 ∧
      ((path z w).eval (s : ℂ)).im = (b : ℝ)/2 := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := path_half_gaussian hz hw s
  refine ⟨a,b,?_,?_⟩
  · norm_num [Complex.mul_re] at ha
    linarith
  · norm_num [Complex.mul_im] at hb
    linarith

theorem seed_real_slice_rational (parentZ parentW : ∀ k : ℕ, Fin 4 ⊕ Fin k)
    (j s : ℕ) (i : Fin 4 ⊕ ℕ) :
    ∃ a b : ℤ, ((Zpath SeedAngularCurrent.hardZ SeedAngularCurrent.hardW parentZ parentW j i).eval (s : ℂ)).re = (a : ℝ)/2 ∧
      ((Zpath SeedAngularCurrent.hardZ SeedAngularCurrent.hardW parentZ parentW j i).eval (s : ℂ)).im = (b : ℝ)/2 :=
  path_rational_components (target_gaussian _ _ seed_hardZ_gaussian j i)
    (target_gaussian _ _ seed_hardW_gaussian j i) s

theorem path_difference_at_I {h : ℕ} (hardZ hardW : Fin h → ℂ)
    (parentZ parentW : ∀ k : ℕ, Fin h ⊕ Fin k) (u : ℂ) (k : ℕ) (i : Fin (h+k)) :
    (PolynomialCurrentPath.difference (Zpath hardZ hardW parentZ parentW u) k i).eval Complex.I =
      (CurrentPolynomialEvolution.difference hardZ parentZ k i).eval u := by
  simp only [PolynomialCurrentPath.difference, eval_sub, Zpath_at_I]
  rw [target_earlier]
  simp [CurrentPolynomialEvolution.difference, eval_sub, target, AngularHierarchy.coordinate, MetricCurrentEvolution.earlier]

theorem path_denominator_at_I {h : ℕ} (hardZ hardW : Fin h → ℂ)
    (parentZ parentW : ∀ k : ℕ, Fin h ⊕ Fin k) (u : ℂ) (n : ℕ) :
    (PolynomialCurrentPath.commonDenominator (Zpath hardZ hardW parentZ parentW u)
      (Wpath hardZ hardW parentZ parentW u) n).eval Complex.I =
      (CurrentPolynomialEvolution.commonDenominator hardZ hardW parentZ parentW n).eval u := by
  induction n with
  | zero => simp [PolynomialCurrentPath.commonDenominator, CurrentPolynomialEvolution.commonDenominator]
  | succ n ih =>
    simp only [PolynomialCurrentPath.commonDenominator, CurrentPolynomialEvolution.commonDenominator,
      denominator, eval_mul, eval_prod]
    rw [ih]
    simp only [Wpath, path_difference_at_I]

theorem seed_path_denominator_lower (parentZ parentW : ∀ k : ℕ, Fin 4 ⊕ Fin k) (j n : ℕ)
    (hl : MetricCurrentEvolution.Legal SeedAngularCurrent.hardZ SeedAngularCurrent.hardW
      parentZ parentW n (j : ℂ)) :
    1 ≤ ‖(PolynomialCurrentPath.commonDenominator
      (Zpath SeedAngularCurrent.hardZ SeedAngularCurrent.hardW parentZ parentW j)
      (Wpath SeedAngularCurrent.hardZ SeedAngularCurrent.hardW parentZ parentW j) n).eval Complex.I‖ := by
  rw [path_denominator_at_I]
  apply gaussian_nonzero_norm
  · exact gaussian_eval (commonDenominator_gaussian _ _ parentZ parentW
      seed_hardZ_gaussian seed_hardW_gaussian n) (gaussian_nat j)
  · exact commonDenominator_eval_ne_zero _ _ parentZ parentW n j hl

#print axioms seed_real_slice_rational
#print axioms seed_path_denominator_lower
end Color.RealSliceGaussian
