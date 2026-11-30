import GluonHardness.BinaryQuadraticRounding
import GluonHardness.FixedAlgebraicCouplingNormalization
import GluonHardness.GaussianRecoveryRuntime

namespace SourceCountingReduction.PrescribedCouplingPrecision
open Turing.MultiTapeTM GaussianInterpolationRuntime RationalInterpolationRuntime GaussianRecoveryRuntime
open Color.BinaryQuadraticRounding FixedCouplingBisection
set_option maxHeartbeats 1000000

def magnitude (y : GaussianFraction) := width y.1+width y.2+1

theorem magnitude_bound (y : GaussianFraction) (hy : Valid y) : ‖complexValue y‖≤(2:ℝ)^magnitude y := by
  have component (s : Fraction) (hd : s.2≠0) : ‖(value s:ℂ)‖≤(2:ℝ)^width s := by
    have he : (value s:ℂ)=((value s:ℝ):ℂ) := by simp
    rw [he,Complex.norm_real,Real.norm_eq_abs]; exact abs_bound s hd
  have ha := component y.1 hy.1
  have hb := component y.2 hy.2
  have ha' : (2:ℝ)^width y.1≤(2:ℝ)^(width y.1+width y.2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hb' : (2:ℝ)^width y.2≤(2:ℝ)^(width y.1+width y.2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h := norm_add_le (value y.1:ℂ) (Complex.I*(value y.2:ℂ))
  rw [norm_mul,Complex.norm_I,one_mul] at h
  unfold complexValue magnitude; rw [pow_succ]; linarith

def guard (c n L : ℕ) := L+c*n+1

def post (scale : ℕ×ℕ → Fraction) (c n L : ℕ) (y : GaussianFraction) : GaussianFraction :=
  let a := scale (n,guard c n L+magnitude y)
  (FixedCouplingPolynomial.multiply a y.1,FixedCouplingPolynomial.multiply a y.2)

abbrev Args := (ℕ×ℕ)×GaussianFraction
abbrev argsEnc := encPair (encPair encUnary encUnary) gaussianEncoding

theorem post_time (scale : ℕ×ℕ → Fraction)
    (hs : ComputableInPolyTime scale (encPair encUnary encUnary) fractionEncoding) (c : ℕ) :
    ComputableInPolyTime (fun x : Args => post scale c x.1.1 x.1.2 x.2) argsEnc gaussianEncoding := by
  unfold post guard magnitude width; fun_prop

theorem post_value (scale : ℕ×ℕ → Fraction) (c n L : ℕ) (y : GaussianFraction) :
    complexValue (post scale c n L y) =
      (lower (scale (n,guard c n L+magnitude y)):ℂ)*complexValue y := by
  simp only [complexValue,post,FixedCouplingPolynomial.multiply_value,Rat.cast_mul]
  simp only [lower,value,Rat.cast_div,Rat.cast_intCast,Complex.ofReal_div,Complex.ofReal_intCast]
  ring

theorem post_valid (scale : ℕ×ℕ → Fraction) (hs : ∀ n k,0<(scale (n,k)).2) (c n L : ℕ)
    (y : GaussianFraction) (hy : Valid y) : Valid (post scale c n L y) :=
  ⟨mul_ne_zero (ne_of_gt (hs ..)) hy.1,mul_ne_zero (ne_of_gt (hs ..)) hy.2⟩

theorem post_error (h : ℝ) (hh : 0<h) (c : ℕ) (hc : h≤(2:ℝ)^c) (scale : ℕ×ℕ → Fraction)
    (hs : ∀ n k,|lower (scale (n,k))-h^n|≤(1/2:ℝ)^k*h^n)
    (n L : ℕ) (target : ℂ) (y : GaussianFraction) (hy : Valid y)
    (he : ‖complexValue y-target‖≤(1/2:ℝ)^guard c n L) :
    ‖complexValue (post scale c n L y)-(h:ℂ)^n*target‖≤(1/2:ℝ)^L := by
  let t := guard c n L
  let m := magnitude y
  let a := lower (scale (n,t+m))
  have hp : h^n≤(2:ℝ)^(c*n) := by rw [pow_mul]; exact pow_le_pow_left₀ hh.le hc _
  have e1 : |a-h^n| *‖complexValue y‖≤(1/2:ℝ)^t*(2:ℝ)^(c*n) := by
    calc
      _ ≤ ((1/2:ℝ)^(t+m)*h^n)*(2:ℝ)^m := mul_le_mul (hs ..) (magnitude_bound y hy) (norm_nonneg _) (by positivity)
      _ = (1/2:ℝ)^t*h^n := by rw [mul_right_comm,FixedAlgebraicCouplingNormalization.dyadic_cancel]
      _ ≤ _ := by gcongr
  have e2 : h^n*‖complexValue y-target‖≤(1/2:ℝ)^t*(2:ℝ)^(c*n) :=
    (mul_le_mul hp he (norm_nonneg _) (by positivity)).trans_eq (mul_comm ..)
  have half : (1/2:ℝ)^t*(2:ℝ)^(c*n)=(1/2:ℝ)^L/2 := by
    dsimp [t,guard]; rw [pow_succ,mul_right_comm,FixedAlgebraicCouplingNormalization.dyadic_cancel]; ring
  rw [post_value]
  change ‖(a:ℂ)*complexValue y-(h:ℂ)^n*target‖≤_
  rw [show (a:ℂ)*complexValue y-(h:ℂ)^n*target=
    ((a-h^n:ℝ):ℂ)*complexValue y+((h^n:ℝ):ℂ)*(complexValue y-target) by push_cast; ring]
  apply (norm_add_le _ _).trans
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hh.le n)]
  rw [half] at e1 e2; linarith

end SourceCountingReduction.PrescribedCouplingPrecision
