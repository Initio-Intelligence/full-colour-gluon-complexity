import GluonHardness.CurrentApproximation
import GluonHardness.CurrentDenominatorBounds

/-! Explicit finite precision and bounded nodes for recovering actual seeded current words. -/
noncomputable section
namespace Color.SeedCurrentRecovery
open CurrentApproximation CurrentInterpolation CurrentDenominatorBounds
open SeedAngularCurrent AngularCurrentLimit MetricCurrentEvolution ColorConservation DipoleWordBounds

def totalGuard (n : ℕ) : ℕ :=
  CurrentPrecision.guard n (sampleCount 4 n) (denominatorGuard n (2*sampleCount 4 n))

theorem recovered_error_explicit (parentZ parentW : ∀ k : ℕ, Fin 4 ⊕ Fin k)
    (ρ : StateMatrix 4) (n : ℕ)
    (hρ : ∀ b, totalCharge 4 b*ρ = 0 ∧ ρ*totalCharge 4 b = 0)
    (nodes values : Fin (sampleCount 4 n) → ℂ) (hi : Function.Injective nodes)
    (hl : ∀ i, Legal hardZ hardW parentZ parentW n (nodes i))
    (hn : ∀ i, ∃ j : ℕ, j ≤ 2*sampleCount 4 n ∧ nodes i = (j : ℂ))
    (L k : ℕ) (hk : L+totalGuard n ≤ k)
    (hv : ∀ i, ‖values i-Matrix.trace (metricEvolution hardZ hardW parentZ parentW ρ n (nodes i))‖ ≤
      (1/2 : ℝ)^k) :
    ‖recovered parentZ parentW n nodes values-Matrix.trace (selectedEvolution parentZ parentW ρ n)‖ ≤
      (1/2 : ℝ)^L := by
  apply recovered_error parentZ parentW ρ n hρ nodes values hi hl hn
    (denominatorGuard n (2*sampleCount 4 n)) L k hk _ hv
  intro i
  obtain ⟨j,hj,he⟩ := hn i
  rw [he]
  exact seed_commonDenominator_dyadic_bound parentZ parentW n j (2*sampleCount 4 n) hj

theorem exists_seed_recovery_nodes (parentZ parentW : ∀ k : ℕ, Fin 4 ⊕ Fin k) (n L : ℕ) :
    ∃ nodes : Fin (sampleCount 4 n) → ℂ, Function.Injective nodes ∧
      (∀ i, Legal hardZ hardW parentZ parentW n (nodes i)) ∧
      (∀ i, ∃ j : ℕ, j ≤ 2*sampleCount 4 n ∧ nodes i = (j : ℂ)) ∧
      ∀ values : Fin (sampleCount 4 n) → ℂ,
        (∀ i, ‖values i-Matrix.trace (metricEvolution hardZ hardW parentZ parentW FourGluonSeed.seed n
          (nodes i))‖ ≤ (1/2 : ℝ)^(L+totalGuard n)) →
        ‖recovered parentZ parentW n nodes values-
          Matrix.trace (selectedEvolution parentZ parentW FourGluonSeed.seed n)‖ ≤ (1/2 : ℝ)^L := by
  obtain ⟨nodes,hi,hl,hn⟩ := exists_bounded_legal_nodes hardZ hardW parentZ parentW n
  have hnodes : ∀ i, ∃ j : ℕ, j ≤ 2*sampleCount 4 n ∧ nodes i = (j : ℂ) := by
    intro i
    obtain ⟨j,hj,he⟩ := hn i
    refine ⟨j+1, ?_, he⟩
    simp only [sampleCount, Nat.add_sub_cancel] at hj ⊢
    omega
  refine ⟨nodes,hi,hl,hnodes,?_⟩
  intro values hv
  exact recovered_error_explicit parentZ parentW FourGluonSeed.seed n seed_color_conservation
    nodes values hi hl hnodes L (L+totalGuard n) (le_refl _) hv

#print axioms recovered_error_explicit
#print axioms exists_seed_recovery_nodes
end Color.SeedCurrentRecovery
