import GluonHardness.FixedCouplingPolynomial
import GluonHardness.FixedAlgebraicCouplingIsolation

/-! A native polynomial-time rational approximation machine for each fixed real
algebraic number. The isolating polynomial and rational endpoints are fixed
finite machine constants; no computability hypothesis on the real is assumed. -/
namespace SourceCountingReduction.FixedAlgebraicCouplingApproximation
open Turing.MultiTapeTM RationalInterpolationRuntime FixedCouplingBisection

 theorem rational_bracket (a b : ℚ) (hab : a<b) :
    ∃(initial : Fraction) (W : Int),0 < initial.2 ∧ 0≤W ∧
      lower initial=(a : ℝ) ∧ upper W initial=(b : ℝ) := by
  let D : Int := (a.den : Int)*(b.den : Int)
  let L : Int := a.num*(b.den : Int)
  let U : Int := b.num*(a.den : Int)
  have ha : (0 : ℝ)<(a.den : ℝ) := by exact_mod_cast a.den_pos
  have hb : (0 : ℝ)<(b.den : ℝ) := by exact_mod_cast b.den_pos
  have hD : 0<D := by dsimp [D]; positivity
  have hl : lower (L,D)=(a : ℝ) := by
    simp only [lower,L,D,Int.cast_mul,Int.cast_natCast]
    rw [mul_div_mul_right _ _ (ne_of_gt hb)]
    exact (Rat.cast_def a).symm
  have hu : upper (U-L) (L,D)=(b : ℝ) := by
    change ((L+(U-L) : Int) : ℝ)/(D : ℝ)=(b : ℝ)
    rw [show L+(U-L)=U by ring]
    simp only [U,D,Int.cast_mul,Int.cast_natCast]
    rw [mul_comm (a.den : ℝ),mul_div_mul_right _ _ (ne_of_gt ha)]
    exact (Rat.cast_def b).symm
  have hW : 0≤U-L := by
    have hh : lower (L,D)≤upper (U-L) (L,D) := by rw [hl,hu]; exact_mod_cast hab.le
    have hd : (0 : ℝ)<(D : ℝ) := by exact_mod_cast hD
    unfold lower upper at hh
    have hh' := (div_le_div_iff_of_pos_right hd).mp hh
    have hz : (0 : ℝ)≤((U-L : Int) : ℝ) := by
      push_cast at hh' ⊢
      linarith
    exact_mod_cast hz
  exact ⟨(L,D),U-L,hD,hW,hl,hu⟩

 theorem exists_approximation (g : ℝ) (hg : IsAlgebraic ℚ g) :
    ∃(approx : Nat→Fraction) (C : ℝ),0≤C ∧
      ComputableInPolyTime approx encUnary fractionEncoding ∧
      (∀k,0<(approx k).2) ∧
      ∀k,|lower (approx k)-g|≤C*(1/2 : ℝ)^k := by
  obtain ⟨P,a,b,hag,hgb,hP⟩ := FixedAlgebraicCouplingIsolation.rational_sign_interval g hg
  have hab : a<b := by exact_mod_cast hag.trans hgb
  obtain ⟨initial,W,hD,hW,hl,hu⟩ := rational_bracket a b hab
  let ts := FixedCouplingPolynomial.terms P
  let test := FixedCouplingPolynomial.test ts
  have htest : ComputableInPolyTime test fractionEncoding encBool := FixedCouplingPolynomial.test_polytime ts
  have ht : ∀s : Fraction,0<s.2 → lower initial≤lower s → lower s≤upper W initial →
      (test s=true ↔ lower s≤g) := by
    intro s hs hslo hshi
    rw [hl] at hslo
    rw [hu] at hshi
    exact (FixedCouplingPolynomial.test_correct ts s (FixedCouplingPolynomial.terms_positive P) hs).trans
      (by rw [FixedCouplingPolynomial.polynomial_terms]; exact hP _ ⟨hslo,hshi⟩)
  refine ⟨run test W initial,(W : ℝ)/(initial.2 : ℝ),by positivity,
    run_polytime test W initial htest,?_,?_⟩
  · intro k
    rw [run_denominator]
    positivity
  · intro k
    apply run_error test W initial g hD hW _ ht k
    rw [hl,hu]
    exact ⟨hag.le,hgb.le⟩

theorem exists_dyadic_approximation (g : ℝ) (hg : IsAlgebraic ℚ g) :
    ∃approx : Nat→Fraction,
      ComputableInPolyTime approx encUnary fractionEncoding ∧
      (∀k,0<(approx k).2) ∧
      ∀k,|lower (approx k)-g|≤(1/2 : ℝ)^k := by
  obtain ⟨approx,C,hC,hpoly,hden,herror⟩ := exists_approximation g hg
  obtain ⟨c,hc⟩ := exists_pow_lt_of_lt_one (by positivity : (0 : ℝ)<1/(C+1))
    (by norm_num : (1/2 : ℝ)<1)
  have hc' : C*(1/2 : ℝ)^c≤1 := by
    have hh := (lt_div_iff₀ (by positivity : (0 : ℝ)<C+1)).mp hc
    have hp : (0 : ℝ)≤(1/2 : ℝ)^c := by positivity
    nlinarith
  refine ⟨fun k=>approx (k+c),hpoly.comp (by fun_prop),fun k=>hden (k+c),?_⟩
  intro k
  calc
    _ ≤ C*(1/2 : ℝ)^(k+c) := herror (k+c)
    _ = (C*(1/2 : ℝ)^c)*(1/2 : ℝ)^k := by rw [pow_add]; ring
    _ ≤ 1*(1/2 : ℝ)^k := mul_le_mul_of_nonneg_right hc' (by positivity)
    _ = _ := one_mul _

#print axioms exists_approximation
#print axioms exists_dyadic_approximation
end SourceCountingReduction.FixedAlgebraicCouplingApproximation
