import GluonHardness.CurrentCoefficientExtraction
import GluonHardness.SeedAngularCurrent

/-! Integer-lattice conditioning of the actual fixed-seed angular denominator. -/
noncomputable section
namespace Color.CurrentGaussianBounds
open Polynomial AngularHierarchy CurrentDenominator CurrentPolynomialEvolution
open CurrentSelectedDenominator SeedAngularCurrent
open scoped BigOperators

def Gaussian (z : ℂ) : Prop := (∃ a : ℤ, z.re = a) ∧ ∃ b : ℤ, z.im = b

theorem gaussian_zero : Gaussian 0 := ⟨⟨0,by norm_num⟩,⟨0,by norm_num⟩⟩
theorem gaussian_one : Gaussian 1 := ⟨⟨1,by norm_num⟩,⟨0,by norm_num⟩⟩
theorem gaussian_I : Gaussian Complex.I := ⟨⟨0,by norm_num⟩,⟨1,by norm_num⟩⟩

theorem gaussian_add {z w : ℂ} (hz : Gaussian z) (hw : Gaussian w) : Gaussian (z+w) := by
  rcases hz with ⟨⟨a,ha⟩,⟨b,hb⟩⟩
  rcases hw with ⟨⟨c,hc⟩,⟨d,hd⟩⟩
  exact ⟨⟨a+c,by simp [ha,hc]⟩,⟨b+d,by simp [hb,hd]⟩⟩

theorem gaussian_neg {z : ℂ} (hz : Gaussian z) : Gaussian (-z) := by
  rcases hz with ⟨⟨a,ha⟩,⟨b,hb⟩⟩
  exact ⟨⟨-a,by simp [ha]⟩,⟨-b,by simp [hb]⟩⟩

theorem gaussian_sub {z w : ℂ} (hz : Gaussian z) (hw : Gaussian w) : Gaussian (z-w) := by
  rw [sub_eq_add_neg]
  exact gaussian_add hz (gaussian_neg hw)

theorem gaussian_mul {z w : ℂ} (hz : Gaussian z) (hw : Gaussian w) : Gaussian (z*w) := by
  rcases hz with ⟨⟨a,ha⟩,⟨b,hb⟩⟩
  rcases hw with ⟨⟨c,hc⟩,⟨d,hd⟩⟩
  exact ⟨⟨a*c-b*d,by simp [Complex.mul_re,ha,hb,hc,hd]⟩,
    ⟨a*d+b*c,by simp [Complex.mul_im,ha,hb,hc,hd]⟩⟩

theorem gaussian_star {z : ℂ} (hz : Gaussian z) : Gaussian (star z) := by
  rcases hz with ⟨⟨a,ha⟩,⟨b,hb⟩⟩
  exact ⟨⟨a,by simpa using ha⟩,⟨-b,by simp [hb]⟩⟩

theorem gaussian_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ)
    (hf : ∀ i ∈ s, Gaussian (f i)) : Gaussian (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using gaussian_zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact gaussian_add (hf i (by simp)) (ih (fun j hj => hf j (by simp [hj])))

theorem gaussian_nonzero_norm {z : ℂ} (hz : Gaussian z) (hne : z ≠ 0) : 1 ≤ ‖z‖ := by
  rcases hz with ⟨⟨a,ha⟩,⟨b,hb⟩⟩
  have hint (k : ℤ) (hk : k ≠ 0) : (1 : ℝ) ≤ |(k : ℝ)| := by
    have hh : (1 : ℤ) ≤ |k| := by
      rcases le_total 0 k with h | h
      · rw [abs_of_nonneg h]; omega
      · rw [abs_of_nonpos h]; omega
    exact_mod_cast hh
  by_cases haz : a = 0
  · have hbz : b ≠ 0 := by
      intro hbz
      apply hne
      apply Complex.ext <;> simp_all
    exact (hint b hbz).trans (by simpa [hb] using Complex.abs_im_le_norm z)
  · exact (hint a haz).trans (by simpa [ha] using Complex.abs_re_le_norm z)

def GaussianPolynomial (P : ℂ[X]) : Prop := ∀ k, Gaussian (P.coeff k)

theorem gaussian_C {z : ℂ} (hz : Gaussian z) : GaussianPolynomial (C z) := by
  intro k
  by_cases hk : k = 0
  · subst k; simpa using hz
  · simpa [coeff_C, hk, Ne.symm hk] using gaussian_zero

theorem gaussian_X : GaussianPolynomial (Polynomial.X : ℂ[X]) := by
  intro k
  by_cases hk : k = 1
  · subst k; simpa using gaussian_one
  · simpa [coeff_X, hk, Ne.symm hk] using gaussian_zero

theorem gaussian_poly_add {P Q : ℂ[X]} (hP : GaussianPolynomial P) (hQ : GaussianPolynomial Q) :
    GaussianPolynomial (P+Q) := fun k => by rw [coeff_add]; exact gaussian_add (hP k) (hQ k)

theorem gaussian_poly_sub {P Q : ℂ[X]} (hP : GaussianPolynomial P) (hQ : GaussianPolynomial Q) :
    GaussianPolynomial (P-Q) := fun k => by rw [coeff_sub]; exact gaussian_sub (hP k) (hQ k)

theorem gaussian_poly_mul {P Q : ℂ[X]} (hP : GaussianPolynomial P) (hQ : GaussianPolynomial Q) :
    GaussianPolynomial (P*Q) := by
  intro k
  rw [coeff_mul]
  exact gaussian_sum _ _ (fun ij _ => gaussian_mul (hP ij.1) (hQ ij.2))

theorem gaussian_poly_one : GaussianPolynomial (1 : ℂ[X]) := by simpa using gaussian_C gaussian_one

theorem gaussian_poly_pow {P : ℂ[X]} (hP : GaussianPolynomial P) (k : ℕ) :
    GaussianPolynomial (P^k) := by
  induction k with
  | zero => simpa using gaussian_poly_one
  | succ k ih => rw [pow_succ]; exact gaussian_poly_mul ih hP

theorem gaussian_poly_prod {ι : Type*} (s : Finset ι) (P : ι → ℂ[X])
    (hP : ∀ i ∈ s, GaussianPolynomial (P i)) : GaussianPolynomial (∏ i ∈ s, P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using gaussian_poly_one
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact gaussian_poly_mul (hP i (by simp)) (ih (fun j hj => hP j (by simp [hj])))

theorem softCoordinate_gaussian {H : Type*} (hard : H → ℂ) (parent : ∀ k : ℕ, H ⊕ Fin k)
    (hh : ∀ i, Gaussian (hard i)) (k : ℕ) : GaussianPolynomial (softCoordinate hard parent k) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rw [softCoordinate]
    apply gaussian_poly_add _ (gaussian_poly_pow gaussian_X _)
    split
    · exact gaussian_C (hh _)
    · rename_i j hj
      exact ih j.val j.isLt

theorem difference_gaussian {h : ℕ} (hard : Fin h → ℂ) (parent : ∀ k : ℕ, Fin h ⊕ Fin k)
    (hh : ∀ i, Gaussian (hard i)) (k : ℕ) (i : Fin (h+k)) :
    GaussianPolynomial (difference hard parent k i) := by
  apply gaussian_poly_sub (softCoordinate_gaussian hard parent hh k)
  unfold earlierCoordinate
  split
  · exact gaussian_C (hh _)
  · exact softCoordinate_gaussian hard parent hh _

theorem residualDenominator_gaussian {h : ℕ} (hardZ hardW : Fin h → ℂ)
    (parentZ parentW : ∀ k : ℕ, Fin h ⊕ Fin k)
    (hZ : ∀ i, Gaussian (hardZ i)) (hW : ∀ i, Gaussian (hardW i)) (n : ℕ) :
    GaussianPolynomial (residualDenominator hardZ hardW parentZ parentW n) := by
  induction n with
  | zero => exact gaussian_poly_one
  | succ n ih =>
    apply gaussian_poly_mul (gaussian_poly_mul _ _) ih
    · exact gaussian_poly_prod _ _ (fun i _ => difference_gaussian hardZ parentZ hZ n i)
    · exact gaussian_poly_prod _ _ (fun i _ => difference_gaussian hardW parentW hW n i)

theorem seed_hardZ_gaussian (i : Fin 4) : Gaussian (hardZ i) := by
  fin_cases i
  · exact gaussian_I
  · exact gaussian_neg gaussian_I
  · exact gaussian_one
  · exact gaussian_neg gaussian_one

theorem seed_hardW_gaussian (i : Fin 4) : Gaussian (hardW i) :=
  gaussian_star (seed_hardZ_gaussian i)

theorem seed_residual_trailing_lower_bound
    (parentZ parentW : ∀ k : ℕ, Fin 4 ⊕ Fin k) (n : ℕ) :
    let R := residualDenominator hardZ hardW parentZ parentW n
    1 ≤ ‖R.coeff R.natTrailingDegree‖ := by
  apply gaussian_nonzero_norm
  · exact residualDenominator_gaussian hardZ hardW parentZ parentW
      seed_hardZ_gaussian seed_hardW_gaussian n _
  · exact coeff_natTrailingDegree_ne_zero.mpr
      (residualDenominator_ne_zero hardZ hardW parentZ parentW n)

#print axioms gaussian_nonzero_norm
#print axioms residualDenominator_gaussian
#print axioms seed_residual_trailing_lower_bound
end Color.CurrentGaussianBounds
