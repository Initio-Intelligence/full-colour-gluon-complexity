import GluonHardness.FixedAlgebraicCouplingApproximation
import Mathlib.Algebra.Order.Ring.Abs

/-! Native rational approximations to powers of a fixed positive algebraic
number, with relative error and unary precision/exponent inputs. -/
namespace SourceCountingReduction.FixedAlgebraicCouplingNormalization
open Turing.MultiTapeTM RationalInterpolationRuntime FixedCouplingBisection
set_option maxHeartbeats 1000000

 theorem dyadic_cancel (k t : Nat) : (1/2 : ℝ)^(k+t)*(2 : ℝ)^t=(1/2 : ℝ)^k := by
  rw [pow_add,mul_assoc,←mul_pow]
  norm_num

 theorem pow_near_one (u : ℝ) (k e : Nat)
    (hu : |u-1|≤(1/2 : ℝ)^(k+2*e)) : |u^e-1|≤(1/2 : ℝ)^k := by
  have hsmall : (1/2 : ℝ)^(k+2*e)≤1 := pow_le_one₀ (by norm_num) (by norm_num)
  have habs : |u|≤2 := by
    have hh := abs_add_le (u-1) (1 : ℝ)
    norm_num at hh
    linarith
  have hmax : max |u| |(1 : ℝ)|≤2 := max_le habs (by norm_num)
  have he : (e : ℝ)≤(2 : ℝ)^e := by exact_mod_cast (Nat.lt_two_pow_self (n := e)).le
  have hp : max |u| |(1 : ℝ)|^(e-1)≤(2 : ℝ)^e := by
    calc
      _ ≤ (2 : ℝ)^(e-1) := pow_le_pow_left₀ (by positivity) hmax _
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  calc
    |u^e-1| = |u^e-(1 : ℝ)^e| := by simp
    _ ≤ |u-1| *e*max |u| |(1 : ℝ)|^(e-1) := abs_pow_sub_pow_le u 1 e
    _ ≤ (1/2 : ℝ)^(k+2*e)*(2 : ℝ)^e*(2 : ℝ)^e := by gcongr
    _ = (1/2 : ℝ)^(k+2*e)*(2 : ℝ)^(2*e) := by rw [two_mul,pow_add]; ring
    _ = _ := dyadic_cancel k (2*e)

attribute [local irreducible] FixedCouplingPolynomial.power

 theorem exists_relative_powers (h : ℝ) (hh : 0<h) (ha : IsAlgebraic ℚ h) :
    ∃scale : Nat×Nat→Fraction,
      ComputableInPolyTime scale (encPair encUnary encUnary) fractionEncoding ∧
      (∀e k,0<(scale (e,k)).2) ∧
      ∀e k,|lower (scale (e,k))-h^e|≤(1/2 : ℝ)^k*h^e := by
  obtain ⟨approx,hpoly,hden,herror⟩ := FixedAlgebraicCouplingApproximation.exists_dyadic_approximation h ha
  obtain ⟨c,hc⟩ := exists_pow_lt_of_lt_one hh (by norm_num : (1/2 : ℝ)<1)
  let scale : Nat×Nat→Fraction := fun z=>FixedCouplingPolynomial.power (approx (z.2+2*z.1+c)) z.1
  have hprec : ComputableInPolyTime (fun z : Nat×Nat=>z.2+2*z.1+c)
      (encPair encUnary encUnary) encUnary := by fun_prop
  have he : ComputableInPolyTime (fun z : Nat×Nat=>z.1)
      (encPair encUnary encUnary) encUnary := .fst _ _
  have hs : ComputableInPolyTime scale (encPair encUnary encUnary) fractionEncoding :=
    FixedCouplingPolynomial.power_polytime.comp ((hpoly.comp hprec).pair he)
  refine ⟨scale,hs,?_,?_⟩
  · intro e k
    simpa only [scale,FixedCouplingPolynomial.power,List.prod_replicate] using pow_pos (hden (k+2*e+c)) e
  · intro e k
    let r := lower (approx (k+2*e+c))
    have hr : |r-h|≤(1/2 : ℝ)^(k+2*e+c) := herror _
    have hu : |r/h-1|≤(1/2 : ℝ)^(k+2*e) := by
      rw [show r/h-1=(r-h)/h by field_simp <;> ring,abs_div,abs_of_pos hh]
      apply (div_le_iff₀ hh).mpr
      calc
        _ ≤ (1/2 : ℝ)^(k+2*e+c) := hr
        _ = (1/2 : ℝ)^(k+2*e)*(1/2 : ℝ)^c := pow_add _ _ _
        _ ≤ (1/2 : ℝ)^(k+2*e)*h := mul_le_mul_of_nonneg_left hc.le (by positivity)
    have hpow := pow_near_one (r/h) k e hu
    have hvalue : lower (scale (e,k))=r^e := by
      simp only [scale,lower,FixedCouplingPolynomial.power,List.prod_replicate,Int.cast_pow,div_pow,r]
    rw [hvalue]
    have heq : r^e-h^e=((r/h)^e-1)*h^e := by rw [div_pow]; field_simp <;> ring
    rw [heq,abs_mul,abs_of_pos (pow_pos hh e)]
    exact mul_le_mul_of_nonneg_right hpow (by positivity)

 theorem exists_inverse_coupling_powers (g : ℝ) (hg : g≠0) (ha : IsAlgebraic ℚ g) :
    ∃scale : Nat×Nat→Fraction,
      ComputableInPolyTime scale (encPair encUnary encUnary) fractionEncoding ∧
      (∀e k,0<(scale (e,k)).2) ∧
      ∀e k,|lower (scale (e,k))-(g^(2*e))⁻¹|≤(1/2 : ℝ)^k*(g^(2*e))⁻¹ := by
  have hh : 0<(g^2)⁻¹ := inv_pos.mpr (sq_pos_of_ne_zero hg)
  obtain ⟨scale,hpoly,hden,herror⟩ := exists_relative_powers ((g^2)⁻¹) hh ((ha.pow 2).inv)
  refine ⟨scale,hpoly,hden,?_⟩
  intro e k
  simpa only [inv_pow,←pow_mul] using herror e k

#print axioms exists_relative_powers
#print axioms exists_inverse_coupling_powers
end SourceCountingReduction.FixedAlgebraicCouplingNormalization
