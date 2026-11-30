import GluonHardness.FixedAlgebraicCouplingNormalization
import GluonHardness.TreeCouplingAmplitude
import GluonHardness.PhysicalEvaluatorPromise

/-! Literal fixed-coupling evaluator contracts and an executed rational
normalization into the existing unit-coupling contract. -/
namespace SourceCountingReduction.FixedCouplingPhysicalEvaluator
open Turing.MultiTapeTM RationalInterpolationRuntime PhysicalAccuracyExtension
open Color Color.FourGluonSeed Color.EncodedPhysicalQuerySemantics Color.RealSliceFiniteQuery
open FixedCouplingBisection
set_option maxHeartbeats 1000000

noncomputable def Accurate (g : ℝ) (q : SharedPhysicalQuery.Query) (a : Fraction) : Prop :=
  ∀n : Nat,q.1.2.length=4+n → 0<q.1.1 →
    (∃E,Admissible (decodedMomenta q n) E) →
    a.2≠0 ∧ ∃E,Admissible (decodedMomenta q n) E ∧
      |(value a : ℝ)-TreeCouplingAmplitude.squaredNorm g (decodedMomenta q n) E 0|≤
        (1/2 : ℝ)^q.2*TreeCouplingAmplitude.squaredNorm g (decodedMomenta q n) E 0

def raise (q : SharedPhysicalQuery.Query) : SharedPhysicalQuery.Query := (q.1,q.2+2)
def normalizeReply (scale : Nat×Nat→Fraction) (q : SharedPhysicalQuery.Query) (a : Fraction) : Fraction :=
  FixedCouplingPolynomial.multiply (scale (q.1.2.length-2,q.2+2)) a
def normalize (scale : Nat×Nat→Fraction) (f : SharedPhysicalQuery.Query→Fraction)
    (q : SharedPhysicalQuery.Query) : Fraction := normalizeReply scale q (f (raise q))

attribute [local irreducible] FixedCouplingPolynomial.multiply

@[fun_prop] theorem raise_polytime : ComputableInPolyTime raise
    SharedPhysicalQueryRuntime.queryEncoding SharedPhysicalQueryRuntime.queryEncoding := by
  unfold raise
  fun_prop

theorem normalize_polytime (scale : Nat×Nat→Fraction)
    (hs : ComputableInPolyTime scale (encPair encUnary encUnary) fractionEncoding)
    (f : SharedPhysicalQuery.Query→Fraction)
    (hf : ComputableInPolyTime f SharedPhysicalQueryRuntime.queryEncoding fractionEncoding) :
    ComputableInPolyTime (normalize scale f) SharedPhysicalQueryRuntime.queryEncoding fractionEncoding := by
  have harg : ComputableInPolyTime (fun q : SharedPhysicalQuery.Query=>(q.1.2.length-2,q.2+2))
      SharedPhysicalQueryRuntime.queryEncoding (encPair encUnary encUnary) := by fun_prop
  exact FixedCouplingPolynomial.multiply_polytime.comp ((hs.comp harg).pair (hf.comp raise_polytime))

 theorem product_error (s b μ : ℝ) (k : Nat) (hμ : 0≤μ)
    (hs : |s-1|≤(1/2 : ℝ)^(k+2)) (hb : |b-μ|≤(1/2 : ℝ)^(k+2)*μ) :
    |s*b-μ|≤(1/2 : ℝ)^k*μ := by
  have hδ : (1/2 : ℝ)^(k+2)≤1 := pow_le_one₀ (by norm_num) (by norm_num)
  have has : |s|≤2 := by
    have hh := abs_add_le (s-1) (1 : ℝ)
    norm_num at hh
    linarith
  calc
    _ = |s*(b-μ)+(s-1)*μ| := by congr 1; ring
    _ ≤ |s*(b-μ)|+|(s-1)*μ| := abs_add_le _ _
    _ = |s| *|b-μ|+|s-1| *μ := by rw [abs_mul,abs_mul,abs_of_nonneg hμ]
    _ ≤ 2*((1/2 : ℝ)^(k+2)*μ)+(1/2 : ℝ)^(k+2)*μ := by gcongr
    _ ≤ (1/2 : ℝ)^k*μ := by rw [pow_add]; norm_num; nlinarith [mul_nonneg (show (0 : ℝ)≤(1/2 : ℝ)^k by positivity) hμ]

 theorem scaled_product_error (r y A μ : ℝ) (k : Nat) (hA : 0<A) (hμ : 0≤μ)
    (hr : |r-A⁻¹|≤(1/2 : ℝ)^(k+2)*A⁻¹)
    (hy : |y-A*μ|≤(1/2 : ℝ)^(k+2)*(A*μ)) :
    |r*y-μ|≤(1/2 : ℝ)^k*μ := by
  have hs : |A*r-1|≤(1/2 : ℝ)^(k+2) := by
    rw [show A*r-1=A*(r-A⁻¹) by field_simp <;> ring,abs_mul,abs_of_pos hA]
    calc
      _ ≤ A*((1/2 : ℝ)^(k+2)*A⁻¹) := mul_le_mul_of_nonneg_left hr hA.le
      _ = _ := by field_simp <;> ring
  have hb : |y/A-μ|≤(1/2 : ℝ)^(k+2)*μ := by
    rw [show y/A-μ=(y-A*μ)/A by field_simp <;> ring,abs_div,abs_of_pos hA]
    apply (div_le_iff₀ hA).mpr
    simpa only [mul_assoc,mul_left_comm,mul_comm] using hy
  have hp := product_error (A*r) (y/A) μ k hμ hs hb
  have he : (A*r)*(y/A)=r*y := by field_simp <;> ring
  rwa [he] at hp

attribute [local irreducible] TreeInclusiveObservable.squaredNorm TreeCouplingAmplitude.squaredNorm
  FixedCouplingPolynomial.power

 theorem normalizeReply_accurate (g : ℝ) (hg : g≠0) (scale : Nat×Nat→Fraction)
    (hden : ∀e k,0<(scale (e,k)).2)
    (hscale : ∀e k,|lower (scale (e,k))-(g^(2*e))⁻¹|≤(1/2 : ℝ)^k*(g^(2*e))⁻¹)
    (q : SharedPhysicalQuery.Query) (a : Fraction) (ha : Accurate g (raise q) a) :
    PhysicalAccuracyExtension.Accurate q (normalizeReply scale q a) := by
  intro n hlen hD hE
  obtain ⟨had,E,hEa,herr⟩ := ha n hlen hD hE
  refine ⟨?_,E,hEa,?_⟩
  · change (FixedCouplingPolynomial.multiply (scale (q.1.2.length-2,q.2+2)) a).2≠0
    unfold FixedCouplingPolynomial.multiply
    exact mul_ne_zero (ne_of_gt (hden _ _)) had
  · rw [normalizeReply,FixedCouplingPolynomial.multiply_value,Rat.cast_mul]
    have hv : ((value (scale (q.1.2.length-2,q.2+2)) : ℚ) : ℝ)=
        lower (scale (q.1.2.length-2,q.2+2)) := by simp [value,lower]
    rw [hv]
    apply scaled_product_error _ _ (g^(2*((4+n)-2))) _ q.2
      (TreeCouplingAmplitude.squaredNorm_factor_pos g hg)
      (TreeInclusiveObservable.squaredNorm_nonneg _ _ _)
    · simpa only [hlen] using hscale (q.1.2.length-2) (q.2+2)
    · have hm : decodedMomenta (raise q) n=decodedMomenta q n := rfl
      rw [TreeCouplingAmplitude.squaredNorm_scaling,hm] at herr
      exact herr

 theorem normalize_accurate (g : ℝ) (hg : g≠0) (scale : Nat×Nat→Fraction)
    (hden : ∀e k,0<(scale (e,k)).2)
    (hscale : ∀e k,|lower (scale (e,k))-(g^(2*e))⁻¹|≤(1/2 : ℝ)^k*(g^(2*e))⁻¹)
    (f : SharedPhysicalQuery.Query→Fraction) (q : SharedPhysicalQuery.Query)
    (hf : Accurate g (raise q) (f (raise q))) :
    PhysicalAccuracyExtension.Accurate q (normalize scale f q) :=
  normalizeReply_accurate g hg scale hden hscale q _ hf

#print axioms normalize_polytime
#print axioms scaled_product_error
#print axioms normalizeReply_accurate
end SourceCountingReduction.FixedCouplingPhysicalEvaluator
