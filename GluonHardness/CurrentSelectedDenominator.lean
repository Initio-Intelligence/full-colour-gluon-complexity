import GluonHardness.CurrentPolynomialEvolution

/-! Remove precisely the explicit angular scaling monomial from the common denominator. -/
noncomputable section
namespace Color.CurrentSelectedDenominator
open Polynomial CurrentDenominator CurrentPolynomialEvolution AngularCurrentLimit AngularHierarchy
open MetricCurrentEvolution ColorConservation DepolarizationMixing DipoleWordBounds
open Filter
open scoped BigOperators Topology

def residualDenominator {h : ℕ} (hardZ hardW : Fin h → ℂ)
    (parentZ parentW : ∀ k : ℕ, Fin h ⊕ Fin k) : ℕ → ℂ[X]
  | 0 => 1
  | n+1 =>
      exceptProduct (difference hardZ parentZ n) (selectedIndex parentZ n) *
      exceptProduct (difference hardW parentW n) (selectedIndex parentW n) *
      residualDenominator hardZ hardW parentZ parentW n

theorem difference_selected {h : ℕ} (hard : Fin h → ℂ)
    (parent : ∀ k : ℕ, Fin h ⊕ Fin k) (n : ℕ) :
    difference hard parent n (selectedIndex parent n) = Polynomial.X^(n+1) := by
  simpa only [difference, selectedIndex, Equiv.symm_apply_apply] using
    recursive_selected_difference hard parent n

theorem denominator_selected_factor {h : ℕ} (hardZ hardW : Fin h → ℂ)
    (parentZ parentW : ∀ k : ℕ, Fin h ⊕ Fin k) (n : ℕ) :
    denominator (difference hardZ parentZ n) (difference hardW parentW n) =
      Polynomial.X^(2*(n+1)) *
      (exceptProduct (difference hardZ parentZ n) (selectedIndex parentZ n) *
       exceptProduct (difference hardW parentW n) (selectedIndex parentW n)) := by
  rw [denominator, ← exceptProduct_mul _ (selectedIndex parentZ n),
    ← exceptProduct_mul _ (selectedIndex parentW n), difference_selected, difference_selected]
  rw [show 2*(n+1) = (n+1)+(n+1) by omega, pow_add]
  ring

theorem commonDenominator_factor {h : ℕ} (hardZ hardW : Fin h → ℂ)
    (parentZ parentW : ∀ k : ℕ, Fin h ⊕ Fin k) (n : ℕ) :
    commonDenominator hardZ hardW parentZ parentW n =
      Polynomial.X^(n*(n+1)) * residualDenominator hardZ hardW parentZ parentW n := by
  induction n with
  | zero => simp [commonDenominator, residualDenominator]
  | succ n ih =>
    rw [commonDenominator, denominator_selected_factor, ih, residualDenominator]
    rw [show (n+1)*(n+1+1) = 2*(n+1)+n*(n+1) by ring, pow_add]
    ring

theorem residualDenominator_ne_zero {h : ℕ} (hardZ hardW : Fin h → ℂ)
    (parentZ parentW : ∀ k : ℕ, Fin h ⊕ Fin k) (n : ℕ) :
    residualDenominator hardZ hardW parentZ parentW n ≠ 0 := by
  intro hz
  have hn := commonDenominator_ne_zero hardZ hardW parentZ parentW n
  rw [commonDenominator_factor, hz, mul_zero] at hn
  exact hn rfl

theorem commonDenominator_eval_ne_zero {h : ℕ} (hardZ hardW : Fin h → ℂ)
    (parentZ parentW : ∀ k : ℕ, Fin h ⊕ Fin k) (n : ℕ) (u : ℂ)
    (hl : Legal hardZ hardW parentZ parentW n u) :
    (commonDenominator hardZ hardW parentZ parentW n).eval u ≠ 0 := by
  induction n with
  | zero => simp [commonDenominator]
  | succ n ih =>
    simp only [commonDenominator, denominator, eval_mul, eval_prod]
    apply mul_ne_zero _ (ih (fun k i => hl ⟨k.val, by omega⟩ i))
    apply mul_ne_zero
    · apply Finset.prod_ne_zero_iff.mpr
      intro i _
      simpa only [difference, eval_sub, emitted, earlier] using (hl ⟨n, by omega⟩ i).1
    · apply Finset.prod_ne_zero_iff.mpr
      intro i _
      simpa only [difference, eval_sub, emitted, earlier] using (hl ⟨n, by omega⟩ i).2

theorem residualDenominator_eval_ne_zero {h : ℕ} (hardZ hardW : Fin h → ℂ)
    (parentZ parentW : ∀ k : ℕ, Fin h ⊕ Fin k) (n : ℕ) (u : ℂ)
    (hl : Legal hardZ hardW parentZ parentW n u) :
    (residualDenominator hardZ hardW parentZ parentW n).eval u ≠ 0 := by
  have hn := commonDenominator_eval_ne_zero hardZ hardW parentZ parentW n u hl
  rw [commonDenominator_factor, eval_mul] at hn
  exact (mul_ne_zero_iff.mp hn).2

theorem scaled_trace_rational_identity {h : ℕ} (hardZ hardW : Fin h → ℂ)
    (parentZ parentW : ∀ k : ℕ, Fin h ⊕ Fin k) (ρ : StateMatrix h) (n : ℕ) (u : ℂ)
    (hρ : ∀ b, totalCharge h b*ρ = 0 ∧ ρ*totalCharge h b = 0)
    (hl : Legal hardZ hardW parentZ parentW n u) :
    (2 : ℂ)^n * (traceNumerator hardZ hardW parentZ parentW ρ n).eval u /
      (residualDenominator hardZ hardW parentZ parentW n).eval u =
      Matrix.trace (((2 : ℂ)^n*u^(n*(n+1))) •
        metricEvolution hardZ hardW parentZ parentW ρ n u) := by
  have hn := residualDenominator_eval_ne_zero hardZ hardW parentZ parentW n u hl
  rw [traceNumerator_metric_eval hardZ hardW parentZ parentW ρ n u hρ hl,
    commonDenominator_factor, eval_mul, eval_pow, eval_X, Matrix.trace_smul]
  simp only [smul_eq_mul]
  field_simp

theorem rational_selected_trace_limit {h : ℕ} (hardZ hardW : Fin h → ℂ)
    (parentZ parentW : ∀ k : ℕ, Fin h ⊕ Fin k) (ρ : StateMatrix h) (n : ℕ)
    (hρ : ∀ b, totalCharge h b*ρ = 0 ∧ ρ*totalCharge h b = 0)
    (hZ : Function.Injective hardZ) (hW : Function.Injective hardW) :
    Tendsto (fun u => (2 : ℂ)^n * (traceNumerator hardZ hardW parentZ parentW ρ n).eval u /
      (residualDenominator hardZ hardW parentZ parentW n).eval u)
      (𝓝[≠] 0) (𝓝 (Matrix.trace (selectedEvolution parentZ parentW ρ n))) := by
  have hm := scaled_metricEvolution_tendsto hardZ hardW parentZ parentW ρ hρ hZ hW n
  have he (x : StateConfiguration (h+n)) :=
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hm x) x
  have ht := tendsto_finsetSum Finset.univ (fun x _ => he x)
  apply ht.congr'
  filter_upwards [eventually_legal hardZ hardW parentZ parentW n] with u hu
  exact (scaled_trace_rational_identity hardZ hardW parentZ parentW ρ n u hρ hu).symm

#print axioms commonDenominator_factor
#print axioms residualDenominator_ne_zero
#print axioms residualDenominator_eval_ne_zero
#print axioms scaled_trace_rational_identity
#print axioms rational_selected_trace_limit
end Color.CurrentSelectedDenominator
