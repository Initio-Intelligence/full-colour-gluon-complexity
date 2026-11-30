import GluonHardness.CurrentPrecision
import GluonHardness.CurrentGaussianBounds
import GluonHardness.LegalIntegerNodes

/-! Finite absolute-error recovery from approximate scalar metric-current samples. -/
noncomputable section
namespace Color.CurrentApproximation
open Polynomial CurrentInterpolation CurrentPolynomialEvolution CurrentSelectedDenominator
open CurrentGaussianBounds SeedAngularCurrent AngularCurrentLimit MetricCurrentEvolution
open ColorConservation DipoleWordBounds CurrentInterpolationError
open scoped BigOperators

def recovered (parentZ parentW : ∀ k : ℕ, Fin 4 ⊕ Fin k) (n : ℕ)
    (nodes values : Fin (sampleCount 4 n) → ℂ) : ℂ :=
  let R := residualDenominator hardZ hardW parentZ parentW n
  ((2 : ℂ)^n / R.coeff R.natTrailingDegree) *
    (interpolatedNumerator hardZ hardW parentZ parentW n nodes values).coeff R.natTrailingDegree

theorem recover_exact (parentZ parentW : ∀ k : ℕ, Fin 4 ⊕ Fin k) (ρ : StateMatrix 4) (n : ℕ)
    (hρ : ∀ b, totalCharge 4 b*ρ = 0 ∧ ρ*totalCharge 4 b = 0)
    (nodes : Fin (sampleCount 4 n) → ℂ) (hi : Function.Injective nodes)
    (hl : ∀ i, Legal hardZ hardW parentZ parentW n (nodes i)) :
    recovered parentZ parentW n nodes
      (fun i => Matrix.trace (metricEvolution hardZ hardW parentZ parentW ρ n (nodes i))) =
      Matrix.trace (selectedEvolution parentZ parentW ρ n) := by
  have ht := recover_selected_trace hardZ hardW parentZ parentW ρ n hρ
    hardZ_injective hardW_injective nodes hi hl
  dsimp only at ht
  rw [ht]
  unfold recovered
  ring

theorem reconstruction_scale_bound (parentZ parentW : ∀ k : ℕ, Fin 4 ⊕ Fin k) (n : ℕ) :
    let R := residualDenominator hardZ hardW parentZ parentW n
    ‖(2 : ℂ)^n / R.coeff R.natTrailingDegree‖ ≤ (2 : ℝ)^n := by
  dsimp only
  rw [div_eq_mul_inv, norm_mul, norm_pow]
  have hi := inv_le_one_of_one_le₀ (seed_residual_trailing_lower_bound parentZ parentW n)
  rw [← norm_inv] at hi
  have ht := mul_le_mul_of_nonneg_left hi (norm_nonneg ((2 : ℂ)^n))
  simpa using ht

theorem recovered_error (parentZ parentW : ∀ k : ℕ, Fin 4 ⊕ Fin k) (ρ : StateMatrix 4) (n : ℕ)
    (hρ : ∀ b, totalCharge 4 b*ρ = 0 ∧ ρ*totalCharge 4 b = 0)
    (nodes values : Fin (sampleCount 4 n) → ℂ) (hi : Function.Injective nodes)
    (hl : ∀ i, Legal hardZ hardW parentZ parentW n (nodes i))
    (hn : ∀ i, ∃ j : ℕ, j ≤ 2*sampleCount 4 n ∧ nodes i = (j : ℂ))
    (b L k : ℕ) (hk : L+CurrentPrecision.guard n (sampleCount 4 n) b ≤ k)
    (hD : ∀ i, ‖(commonDenominator hardZ hardW parentZ parentW n).eval (nodes i)‖ ≤ (2 : ℝ)^b)
    (hv : ∀ i, ‖values i-Matrix.trace (metricEvolution hardZ hardW parentZ parentW ρ n (nodes i))‖ ≤
      (1/2 : ℝ)^k) :
    ‖recovered parentZ parentW n nodes values-Matrix.trace (selectedEvolution parentZ parentW ρ n)‖ ≤
      (1/2 : ℝ)^L := by
  let N := sampleCount 4 n
  have hnodes : ∀ i ∈ (Finset.univ : Finset (Fin N)), ‖nodes i‖ ≤ 2*(N : ℝ) := by
    intro i _
    obtain ⟨j,hj,he⟩ := hn i
    rw [he, Complex.norm_natCast]
    exact_mod_cast hj
  have hsep : ∀ i ∈ (Finset.univ : Finset (Fin N)), ∀ j ∈ Finset.univ,
      j ≠ i → ‖(nodes i-nodes j)⁻¹‖ ≤ 1 := by
    intro i _ j _ hji
    obtain ⟨a,_,ha⟩ := hn i
    obtain ⟨b,_,hb⟩ := hn j
    rw [ha,hb]
    apply natural_node_spacing
    intro hab
    apply hji
    apply hi
    rw [ha,hb,hab]
  rw [← recover_exact parentZ parentW ρ n hρ nodes hi hl]
  let R := residualDenominator hardZ hardW parentZ parentW n
  have ht := weighted_reconstruction_error Finset.univ nodes
    (fun i => (commonDenominator hardZ hardW parentZ parentW n).eval (nodes i)) values
    (fun i => Matrix.trace (metricEvolution hardZ hardW parentZ parentW ρ n (nodes i)))
    ((2 : ℂ)^n / R.coeff R.natTrailingDegree) (2*(N : ℝ)) ((2 : ℝ)^b) ((1/2 : ℝ)^k)
    ((2 : ℝ)^n) (by positivity) (by positivity) (by positivity) (by positivity)
    hnodes hsep (fun i _ => hD i) (fun i _ => hv i) (reconstruction_scale_bound parentZ parentW n)
    R.natTrailingDegree
  change ‖recovered parentZ parentW n nodes values - _‖ ≤ _ at ht
  have hb := CurrentPrecision.error_le_dyadic n N b L k hk
  apply ht.trans
  simpa only [Finset.card_univ, Fintype.card_fin] using (show
    (2 : ℝ)^n*((N : ℝ)*((2 : ℝ)^b*(1/2 : ℝ)^k)*(1+2*(N : ℝ))^N) ≤ (1/2 : ℝ)^L by
      convert hb using 1
      ring)

#print axioms recover_exact
#print axioms reconstruction_scale_bound
#print axioms recovered_error
end Color.CurrentApproximation
