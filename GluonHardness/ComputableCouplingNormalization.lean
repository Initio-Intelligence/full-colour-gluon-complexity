import GluonHardness.FixedAlgebraicCouplingNormalization

/-! Rational approximations, with relative error and unary precision/exponent
inputs, to inverse even powers of a fixed nonzero polynomial-time computable
real. Algebraicity is not used: the only input is a polynomial-time machine
producing dyadically convergent rational approximations of the real. -/
namespace SourceCountingReduction.ComputableCouplingNormalization
open Turing.MultiTapeTM RationalInterpolationRuntime FixedCouplingBisection
set_option maxHeartbeats 1000000

/-- A real is polynomial-time computable when a polynomial-time machine maps a
unary precision `m` to a fraction with nonzero denominator within `2^{-m}`. -/
def PolyTimeComputableReal (g : ℝ) : Prop :=
  ∃a : Nat→Fraction,ComputableInPolyTime a encUnary fractionEncoding ∧
    ∀m,(a m).2≠0 ∧ |((value (a m) : ℚ) : ℝ)-g|≤(1/2 : ℝ)^m

theorem value_cast (x : Fraction) : ((value x : ℚ) : ℝ)=lower x := by simp [value,lower]

/-- Every real algebraic number is polynomial-time computable in this sense. -/
theorem PolyTimeComputableReal.of_isAlgebraic (g : ℝ) (ha : IsAlgebraic ℚ g) :
    PolyTimeComputableReal g := by
  obtain ⟨approx,hpoly,hden,herror⟩ :=
    FixedAlgebraicCouplingApproximation.exists_dyadic_approximation g ha
  refine ⟨approx,hpoly,fun m=>⟨ne_of_gt (hden m),?_⟩⟩
  rw [value_cast]
  exact herror m

def inverseSquare (x : Fraction) : Fraction := (x.2*x.2,x.1*x.1)

theorem inverseSquare_polytime :
    ComputableInPolyTime inverseSquare fractionEncoding fractionEncoding := by
  unfold inverseSquare
  fun_prop

theorem inverseSquare_lower (x : Fraction) : lower (inverseSquare x)=((lower x)^2)⁻¹ := by
  simp only [lower,inverseSquare,Int.cast_mul]
  rw [div_pow,inv_div]
  ring

 theorem inverse_square_error (v g δ ε : ℝ) (hg : g≠0) (hε : 0≤ε) (hv : |v-g|≤δ)
    (h1 : δ≤|g|/2) (h2 : δ≤ε*(|g|^3/10)) :
    v≠0 ∧ |(v^2)⁻¹-(g^2)⁻¹|≤ε := by
  have hG : 0 < |g| := abs_pos.mpr hg
  have hδ : 0≤δ := (abs_nonneg _).trans hv
  have hlow : |g|/2≤|v| := by
    have hh := abs_sub_abs_le_abs_sub g v
    rw [abs_sub_comm g v] at hh
    linarith
  have hup : |v|≤3*|g|/2 := by
    have hh := abs_sub_abs_le_abs_sub v g
    linarith
  have hvpos : 0 < |v| := by linarith
  have hv0 : v≠0 := abs_pos.mp hvpos
  refine ⟨hv0,?_⟩
  have hv2 : |g|^2/4≤v^2 := by
    rw [←sq_abs v]
    nlinarith
  have hg2 : g^2=|g|^2 := (sq_abs g).symm
  have hnum : |g^2-v^2|≤δ*(5*|g|/2) := by
    rw [show g^2-v^2=(g-v)*(g+v) by ring,abs_mul,abs_sub_comm g v]
    have hs : |g+v|≤5*|g|/2 := (abs_add_le g v).trans (by linarith)
    exact mul_le_mul hv hs (abs_nonneg _) hδ
  have hv2pos : 0<v^2 := by positivity
  have hg2pos : 0<g^2 := by positivity
  have hprod : 0<v^2*g^2 := mul_pos hv2pos hg2pos
  rw [show (v^2)⁻¹-(g^2)⁻¹=(g^2-v^2)/(v^2*g^2) by field_simp <;> ring,abs_div,
    abs_of_pos hprod,div_le_iff₀ hprod]
  calc
    |g^2-v^2| ≤ δ*(5*|g|/2) := hnum
    _ ≤ ε*(|g|^3/10)*(5*|g|/2) := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = ε*(|g|^2/4*|g|^2) := by ring
    _ ≤ ε*(v^2*|g|^2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hv2 (by positivity)) hε
    _ = ε*(v^2*g^2) := by rw [hg2]

 theorem exists_inverse_square_approximation (g : ℝ) (hg : g≠0)
    (hcomp : PolyTimeComputableReal g) :
    ∃approx : Nat→Fraction,
      ComputableInPolyTime approx encUnary fractionEncoding ∧
      (∀k,0<(approx k).2) ∧
      ∀k,|lower (approx k)-(g^2)⁻¹|≤(1/2 : ℝ)^k := by
  obtain ⟨a,hpoly,ha⟩ := hcomp
  have hG : 0 < |g| := abs_pos.mpr hg
  obtain ⟨c,hc⟩ := exists_pow_lt_of_lt_one
    (lt_min (half_pos hG) (div_pos (pow_pos hG 3) (by norm_num)) :
      (0 : ℝ) < min (|g|/2) (|g|^3/10)) (by norm_num : (1/2 : ℝ)<1)
  have hc1 : (1/2 : ℝ)^c≤|g|/2 := hc.le.trans (min_le_left _ _)
  have hc2 : (1/2 : ℝ)^c≤|g|^3/10 := hc.le.trans (min_le_right _ _)
  have hshift : ComputableInPolyTime (fun k : Nat=>k+c) encUnary encUnary := by fun_prop
  have key : ∀k,lower (a (k+c))≠0 ∧
      |((lower (a (k+c)))^2)⁻¹-(g^2)⁻¹|≤(1/2 : ℝ)^k := by
    intro k
    have herr := (ha (k+c)).2
    rw [value_cast] at herr
    have hk1 : (1/2 : ℝ)^k≤1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hk0 : (0 : ℝ)≤(1/2 : ℝ)^k := by positivity
    have hc0 : (0 : ℝ)≤(1/2 : ℝ)^c := by positivity
    apply inverse_square_error _ g ((1/2 : ℝ)^(k+c)) _ hg hk0 herr
    · rw [pow_add]
      calc
        _ ≤ 1*(1/2 : ℝ)^c := mul_le_mul_of_nonneg_right hk1 hc0
        _ ≤ _ := by rw [one_mul]; exact hc1
    · rw [pow_add]
      exact mul_le_mul_of_nonneg_left hc2 hk0
  refine ⟨fun k=>inverseSquare (a (k+c)),inverseSquare_polytime.comp (hpoly.comp hshift),?_,?_⟩
  · intro k
    have hn : (a (k+c)).1≠0 := by
      intro hz
      apply (key k).1
      simp [lower,hz]
    exact mul_self_pos.mpr hn
  · intro k
    change |lower (inverseSquare (a (k+c)))-(g^2)⁻¹|≤_
    rw [inverseSquare_lower]
    exact (key k).2

attribute [local irreducible] FixedCouplingPolynomial.power

/-- The power step of `FixedAlgebraicCouplingNormalization.exists_relative_powers`,
stated for an arbitrary polynomial-time dyadic approximation of a positive real. -/
 theorem relative_powers_of_approximation (h : ℝ) (hh : 0<h) (approx : Nat→Fraction)
    (hpoly : ComputableInPolyTime approx encUnary fractionEncoding)
    (hden : ∀k,0<(approx k).2)
    (herror : ∀k,|lower (approx k)-h|≤(1/2 : ℝ)^k) :
    ∃scale : Nat×Nat→Fraction,
      ComputableInPolyTime scale (encPair encUnary encUnary) fractionEncoding ∧
      (∀e k,0<(scale (e,k)).2) ∧
      ∀e k,|lower (scale (e,k))-h^e|≤(1/2 : ℝ)^k*h^e := by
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
    have hpow := FixedAlgebraicCouplingNormalization.pow_near_one (r/h) k e hu
    have hvalue : lower (scale (e,k))=r^e := by
      simp only [scale,lower,FixedCouplingPolynomial.power,List.prod_replicate,Int.cast_pow,div_pow,r]
    rw [hvalue]
    have heq : r^e-h^e=((r/h)^e-1)*h^e := by rw [div_pow]; field_simp <;> ring
    rw [heq,abs_mul,abs_of_pos (pow_pos hh e)]
    exact mul_le_mul_of_nonneg_right hpow (by positivity)

/-- The scale consumed by the fixed-coupling evaluator transfer, for every
nonzero polynomial-time computable real coupling. -/
 theorem exists_inverse_coupling_powers (g : ℝ) (hg : g≠0) (hcomp : PolyTimeComputableReal g) :
    ∃scale : Nat×Nat→Fraction,
      ComputableInPolyTime scale (encPair encUnary encUnary) fractionEncoding ∧
      (∀e k,0<(scale (e,k)).2) ∧
      ∀e k,|lower (scale (e,k))-(g^(2*e))⁻¹|≤(1/2 : ℝ)^k*(g^(2*e))⁻¹ := by
  have hh : 0<(g^2)⁻¹ := inv_pos.mpr (sq_pos_of_ne_zero hg)
  obtain ⟨approx,hpoly,hden,herror⟩ := exists_inverse_square_approximation g hg hcomp
  obtain ⟨scale,hs,hsden,hserror⟩ :=
    relative_powers_of_approximation ((g^2)⁻¹) hh approx hpoly hden herror
  refine ⟨scale,hs,hsden,?_⟩
  intro e k
  simpa only [inv_pow,←pow_mul] using hserror e k

#print axioms PolyTimeComputableReal.of_isAlgebraic
#print axioms exists_inverse_square_approximation
#print axioms exists_inverse_coupling_powers
end SourceCountingReduction.ComputableCouplingNormalization
