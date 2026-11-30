import GluonHardness.CurrentCoefficientExtraction
import Mathlib.LinearAlgebra.Lagrange

/-! Finite exact interpolation identity for the selected scalar current trace. -/
noncomputable section
namespace Color.CurrentInterpolation
open Polynomial CurrentPolynomialEvolution CurrentSelectedDenominator CurrentCoefficientExtraction
open AngularCurrentLimit MetricCurrentEvolution ColorConservation DipoleWordBounds
open scoped BigOperators

def sampleCount (h n : ℕ) := 2*(h+n)*n*(n+1)+1

def interpolatedNumerator {h : ℕ} (hardZ hardW : Fin h → ℂ)
    (parentZ parentW : ∀ k : ℕ, Fin h ⊕ Fin k) (n : ℕ)
    (nodes samples : Fin (sampleCount h n) → ℂ) : ℂ[X] :=
  Lagrange.interpolate Finset.univ nodes (fun i =>
    (commonDenominator hardZ hardW parentZ parentW n).eval (nodes i) * samples i)

theorem interpolate_metric_trace {h : ℕ} (hardZ hardW : Fin h → ℂ)
    (parentZ parentW : ∀ k : ℕ, Fin h ⊕ Fin k) (ρ : StateMatrix h) (n : ℕ)
    (hρ : ∀ b, totalCharge h b*ρ = 0 ∧ ρ*totalCharge h b = 0)
    (nodes : Fin (sampleCount h n) → ℂ) (hi : Function.Injective nodes)
    (hl : ∀ i, Legal hardZ hardW parentZ parentW n (nodes i)) :
    traceNumerator hardZ hardW parentZ parentW ρ n =
      interpolatedNumerator hardZ hardW parentZ parentW n nodes
        (fun i => Matrix.trace (metricEvolution hardZ hardW parentZ parentW ρ n (nodes i))) := by
  apply Lagrange.eq_interpolate_of_eval_eq _ (fun i _ j _ hij => hi hij)
  · simp only [Finset.card_univ, Fintype.card_fin]
    calc
      _ ≤ ((traceNumerator hardZ hardW parentZ parentW ρ n).natDegree : WithBot ℕ) := degree_le_natDegree
      _ < (sampleCount h n : WithBot ℕ) := by
        exact_mod_cast Nat.lt_succ_of_le (traceNumerator_degree hardZ hardW parentZ parentW ρ n)
  · intro i _
    exact traceNumerator_metric_eval hardZ hardW parentZ parentW ρ n (nodes i) hρ (hl i)

theorem recover_selected_trace {h : ℕ} (hardZ hardW : Fin h → ℂ)
    (parentZ parentW : ∀ k : ℕ, Fin h ⊕ Fin k) (ρ : StateMatrix h) (n : ℕ)
    (hρ : ∀ b, totalCharge h b*ρ = 0 ∧ ρ*totalCharge h b = 0)
    (hZ : Function.Injective hardZ) (hW : Function.Injective hardW)
    (nodes : Fin (sampleCount h n) → ℂ) (hi : Function.Injective nodes)
    (hl : ∀ i, Legal hardZ hardW parentZ parentW n (nodes i)) :
    let R := residualDenominator hardZ hardW parentZ parentW n
    let P := interpolatedNumerator hardZ hardW parentZ parentW n nodes
      (fun i => Matrix.trace (metricEvolution hardZ hardW parentZ parentW ρ n (nodes i)))
    Matrix.trace (selectedEvolution parentZ parentW ρ n) =
      (2 : ℂ)^n * P.coeff R.natTrailingDegree / R.coeff R.natTrailingDegree := by
  dsimp only
  rw [← interpolate_metric_trace hardZ hardW parentZ parentW ρ n hρ nodes hi hl]
  exact selected_trace_coefficient hardZ hardW parentZ parentW ρ n hρ hZ hW

#print axioms interpolate_metric_trace
#print axioms recover_selected_trace
end Color.CurrentInterpolation
