import GluonHardness.MultiSoftCoefficientBound
import GluonHardness.MultiSoftIntegralCoefficients
import GluonHardness.RealPolynomialUnitBounds

/-! Quantitative control of actual channel units after extracting a monomial.
The monomial factorization and nonzero constant are explicit inputs. -/
noncomputable section
namespace Color.MultiSoftUnitBounds
open Polynomial FourGluonSeed MultiSoftPolynomial MultiSoftCoefficientBound

theorem factor_coeff {P U : ℝ[X]} {d : ℕ} (h : P = Polynomial.X^d*U) (k : ℕ) :
    U.coeff k = P.coeff (k+d) := by rw [h,coeff_X_pow_mul]

theorem factor_degree {P U : ℝ[X]} {d : ℕ} (h : P = Polynomial.X^d*U) :
    U.natDegree ≤ P.natDegree := by
  by_cases hu : U = 0
  · simp [hu]
  · rw [h,natDegree_X_pow_mul d hu]
    omega

theorem channel_unit_degree {m : ℕ} (q : Fin m → R4) (S : Finset (Fin 4 ⊕ Fin m))
    (U : ℝ[X]) (d : ℕ) (h : channelNumerator q S = Polynomial.X^d*U) :
    U.natDegree ≤ 4*m := (factor_degree h).trans (channelNumerator_degree q S)

theorem channel_unit_coeff {m : ℕ} (q : Fin m → R4) (A : ℝ) (hA : 0 ≤ A)
    (hq : ∀ i μ, |q i μ| ≤ A) (S : Finset (Fin 4 ⊕ Fin m))
    (U : ℝ[X]) (d : ℕ) (h : channelNumerator q S = Polynomial.X^d*U) :
    ∀ k, |U.coeff k| ≤ channelBound m A := by
  intro k
  rw [factor_coeff h]
  exact channelNumerator_bound q A hA hq S _

theorem channel_unit_zero_lower {m : ℕ} (q : Fin m → R4)
    (hq : ∀ i μ, ∃ z : ℤ, (4 : ℝ)*q i μ = (z : ℝ))
    (S : Finset (Fin 4 ⊕ Fin m)) (U : ℝ[X]) (d : ℕ)
    (h : channelNumerator q S = Polynomial.X^d*U) (h0 : U.eval 0 ≠ 0) :
    (1/256 : ℝ) ≤ |U.eval 0| := by
  have he : U.eval 0 = (channelNumerator q S).coeff d := by
    simpa only [coeff_zero_eq_eval_zero,zero_add] using factor_coeff h 0
  rw [he]
  exact MultiSoftIntegralCoefficients.quarter_channel_coeff_lower q hq S d (he ▸ h0)

def variationScale (m : ℕ) (A : ℝ) : ℝ := (4*m+1)*channelBound m A

theorem channel_unit_bounds {m : ℕ} (q : Fin m → R4) (A : ℝ) (hA : 0 ≤ A)
    (hq : ∀ i μ, |q i μ| ≤ A)
    (hqi : ∀ i μ, ∃ z : ℤ, (4 : ℝ)*q i μ = (z : ℝ))
    (S : Finset (Fin 4 ⊕ Fin m)) (U : ℝ[X]) (d : ℕ)
    (h : channelNumerator q S = Polynomial.X^d*U) (h0 : U.eval 0 ≠ 0)
    (t : ℝ) (ht : |t| ≤ 1) (hsmall : variationScale m A*|t| ≤ 1/512) :
    (1/512 : ℝ) ≤ |U.eval t| ∧ |(U.eval t)⁻¹| ≤ 512 ∧
      |(U.eval t)⁻¹-(U.eval 0)⁻¹| ≤ 131072*variationScale m A*|t| := by
  have hd := channel_unit_degree q S U d h
  have hc := channel_unit_coeff q A hA hq S U d h
  have hC : 0 ≤ channelBound m A := (abs_nonneg _).trans (hc 0)
  have hl := channel_unit_zero_lower q hqi S U d h h0
  have hs : ((4*m : ℕ)+1 : ℝ)*channelBound m A*|t| ≤ (1/256 : ℝ)/2 := by
    convert hsmall using 1 <;> norm_num [variationScale]
  have hlow := RealPolynomialUnitBounds.unit_lower_bound U (4*m) (channelBound m A) (1/256)
    hd hC hc hl t ht hs
  have hinv := RealPolynomialUnitBounds.unit_inverse_bound U (4*m) (channelBound m A) (1/256)
    hd hC hc (by norm_num) hl t ht hs
  have hdiff := RealPolynomialUnitBounds.unit_inverse_difference_bound U (4*m) (channelBound m A) (1/256)
    hd hC hc (by norm_num) hl t ht hs
  refine ⟨by norm_num at hlow ⊢; exact hlow,by norm_num at hinv ⊢; exact hinv,?_⟩
  convert hdiff using 1
  simp only [variationScale,Nat.cast_mul,Nat.cast_ofNat]
  ring

#print axioms channel_unit_zero_lower
#print axioms channel_unit_bounds
end Color.MultiSoftUnitBounds
