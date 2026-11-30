import GluonHardness.StreamingAccumulator
import GluonHardness.ConjugationClosedCoupling

namespace Color.StreamingCoupledAccuracy
open Turing.MultiTapeTM SourceCountingReduction RationalInterpolationRuntime GaussianRecoveryRuntime
open PhysicalTreeMagnitude RationalPolarizationFrame FourGluonSeed BinaryScatteringPreparation
open FixedCouplingTreeMagnitude

def evaluate {n} (scale : ℕ×ℕ → Fraction) (p : Momenta) (r : Fin n) (floorBits k : ℕ) :=
  let b := StreamingScalarEvaluator.guard n+(k+floorBits+3)
  mulFraction (scale (n-2,k+3)) (StreamingAccumulator.evaluate p r b,(2:ℤ)^b)

private theorem product_error {u v a s d : ℝ} (ha : 0≤a) (hs : 0≤s) (hd : 0≤d) (hd' : d≤1)
    (hu : |u-a|≤d*a) (hv : |v-s|≤d*s) : |u*v-a*s|≤3*d*(a*s) := by
  have huu := (abs_add_le (u-a) a).trans (add_le_add hu (le_of_eq (abs_of_nonneg ha)))
  rw [sub_add_cancel] at huu
  have h2 := mul_le_mul huu hv (abs_nonneg _) (by positivity)
  have h1 := mul_le_mul_of_nonneg_right hu hs
  rw [show u*v-a*s=(u-a)*s+u*(v-s) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg hs]
  apply (add_le_add h1 h2).trans
  nlinarith [mul_le_mul_of_nonneg_right hd' (mul_nonneg (mul_nonneg hd ha) hs)]

theorem relative_of_scale (g : ℂ) (scale : ℕ×ℕ → Fraction)
    (hd : ∀ e k,0<(scale (e,k)).2)
    (hscale : ∀ e k,|FixedCouplingBisection.lower (scale (e,k))-(Complex.normSq g)^e|≤
      (1/2:ℝ)^k*(Complex.normSq g)^e) :
    ∀ {n} (p : Fin n → Mom) (r : Fin n) (f k : ℕ),
      let v := fun i => liftQ (p i)
      let E := fun i a => liftQ (frame (p i) a)
      let S := TreeInclusiveObservable.squaredNorm v E r
      1/(2:ℝ)^f≤S → (evaluate scale (encoded p) r f k).2≠0 ∧
        |(value (evaluate scale (encoded p) r f k):ℝ)-helicityNorm g v E r|≤
          (1/2:ℝ)^k*helicityNorm g v E r := by
  intro n p r f k v E S hf
  let b := StreamingScalarEvaluator.guard n+(k+f+3)
  let a := Complex.normSq g^(n-2)
  let u := FixedCouplingBisection.lower (scale (n-2,k+3))
  let y := DyadicCircuitEvaluation.decode b (StreamingAccumulator.evaluate (encoded p) r b)
  have he := StreamingScalarEvaluator.absolute p r (k+f+3)
  have hh : |y-S|≤1/(2:ℝ)^(k+f+3) := by
    simpa only [y,b,S,v,E,StreamingAccumulator.agrees] using he
  have dy : |y-S|≤(1/2:ℝ)^(k+3)*S := by
    apply hh.trans
    calc
      _ = (1/2:ℝ)^(k+3)*(1/(2:ℝ)^f) := by simp [pow_add,div_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hf (by positivity)
  have hS : 0≤S := TreeInclusiveObservable.squaredNorm_nonneg _ _ _
  have hA : 0≤a := pow_nonneg (Complex.normSq_nonneg _) _
  have hh' := product_error hA hS (by positivity : 0≤(1/2:ℝ)^(k+3))
    (pow_le_one₀ (by norm_num) (by norm_num)) (hscale (n-2) (k+3)) dy
  refine ⟨mul_ne_zero (hd _ _).ne' (by positivity),?_⟩
  rw [factor]
  change |(value (evaluate scale (encoded p) r f k):ℝ)-a*S|≤(1/2:ℝ)^k*(a*S)
  have hout : (value (evaluate scale (encoded p) r f k):ℝ)=u*y := by
    rw [evaluate,mulFraction_value,Rat.cast_mul]
    simp only [value,Rat.cast_div,Rat.cast_intCast,
      u,y,FixedCouplingBisection.lower,DyadicCircuitEvaluation.decode,b,Int.cast_pow,Int.cast_ofNat]
    norm_cast
  rw [hout]
  apply hh'.trans (mul_le_mul_of_nonneg_right _ (mul_nonneg hA hS))
  rw [pow_add]
  nlinarith [show 0≤(1/2:ℝ)^k by positivity]

theorem exists_evaluator (g : ℂ) (hg : g≠0) (ha : IsAlgebraic ℚ g) :
    ∃ scale : ℕ×ℕ → Fraction,ComputableInPolyTime scale (encPair encUnary encUnary) fractionEncoding ∧
    ∀ {n} (p : Fin n → Mom) (r : Fin n) (f k : ℕ),
      let v := fun i => liftQ (p i)
      let E := fun i a => liftQ (frame (p i) a)
      let S := TreeInclusiveObservable.squaredNorm v E r
      1/(2:ℝ)^f≤S → (evaluate scale (encoded p) r f k).2≠0 ∧
        |(value (evaluate scale (encoded p) r f k):ℝ)-helicityNorm g v E r|≤
          (1/2:ℝ)^k*helicityNorm g v E r := by
  obtain ⟨scale,ht,hd,hscale⟩ := ConjugationClosedCoupling.powers g hg ha
  exact ⟨scale,ht,relative_of_scale g scale hd hscale⟩

end Color.StreamingCoupledAccuracy
