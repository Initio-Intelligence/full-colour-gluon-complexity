import GluonHardness.PolynomialLimitCoefficient

/-! Exact scalar coefficient selected by the actual angular-current limit. -/
noncomputable section
namespace Color.CurrentCoefficientExtraction
open Polynomial Filter CurrentDenominator CurrentPolynomialEvolution CurrentSelectedDenominator
open AngularCurrentLimit MetricCurrentEvolution ColorConservation DepolarizationMixing DipoleWordBounds
open scoped Topology BigOperators

theorem residual_degree_bound {h : ℕ} (hardZ hardW : Fin h → ℂ)
    (parentZ parentW : ∀ k : ℕ, Fin h ⊕ Fin k) (n : ℕ) :
    (residualDenominator hardZ hardW parentZ parentW n).natDegree ≤ 2*(h+n)*n*(n+1) := by
  have hd := commonDenominator_degree hardZ hardW parentZ parentW n
  rw [commonDenominator_factor, natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero)
    (residualDenominator_ne_zero hardZ hardW parentZ parentW n)] at hd
  have hb := degreeBudget_polynomial h n
  omega

theorem selected_trace_coefficient {h : ℕ} (hardZ hardW : Fin h → ℂ)
    (parentZ parentW : ∀ k : ℕ, Fin h ⊕ Fin k) (ρ : StateMatrix h) (n : ℕ)
    (hρ : ∀ b, totalCharge h b*ρ = 0 ∧ ρ*totalCharge h b = 0)
    (hZ : Function.Injective hardZ) (hW : Function.Injective hardW) :
    let R := residualDenominator hardZ hardW parentZ parentW n
    Matrix.trace (selectedEvolution parentZ parentW ρ n) =
      (2 : ℂ)^n * (traceNumerator hardZ hardW parentZ parentW ρ n).coeff R.natTrailingDegree /
        R.coeff R.natTrailingDegree := by
  let R := residualDenominator hardZ hardW parentZ parentW n
  let P := traceNumerator hardZ hardW parentZ parentW ρ n
  let F := fun u => (2 : ℂ)^n * P.eval u / R.eval u
  have hlim : Tendsto F (𝓝[≠] 0) (𝓝 (Matrix.trace (selectedEvolution parentZ parentW ρ n))) :=
    rational_selected_trace_limit hardZ hardW parentZ parentW ρ n hρ hZ hW
  have he : ∀ᶠ u in 𝓝[≠] (0 : ℂ), F u * R.eval u = (C ((2 : ℂ)^n)*P).eval u := by
    filter_upwards [eventually_legal hardZ hardW parentZ parentW n] with u hu
    have hn : R.eval u ≠ 0 := residualDenominator_eval_ne_zero hardZ hardW parentZ parentW n u hu
    simp only [F, eval_mul, eval_C]
    exact div_mul_cancel₀ _ hn
  have hc := PolynomialLimitCoefficient.coefficient_at_order (C ((2 : ℂ)^n)*P) R F
    (Matrix.trace (selectedEvolution parentZ parentW ρ n)) hlim he R.natTrailingDegree
    (fun i hi => coeff_eq_zero_of_lt_natTrailingDegree hi)
  have hn : R.coeff R.natTrailingDegree ≠ 0 :=
    coeff_natTrailingDegree_ne_zero.mpr (residualDenominator_ne_zero hardZ hardW parentZ parentW n)
  rw [coeff_C_mul] at hc
  exact (eq_div_iff hn).mpr hc.symm

theorem extraction_order_bound {h : ℕ} (hardZ hardW : Fin h → ℂ)
    (parentZ parentW : ∀ k : ℕ, Fin h ⊕ Fin k) (n : ℕ) :
    (residualDenominator hardZ hardW parentZ parentW n).natTrailingDegree ≤ 2*(h+n)*n*(n+1) :=
  (natTrailingDegree_le_natDegree _).trans (residual_degree_bound hardZ hardW parentZ parentW n)

#print axioms residual_degree_bound
#print axioms selected_trace_coefficient
#print axioms extraction_order_bound
end Color.CurrentCoefficientExtraction
