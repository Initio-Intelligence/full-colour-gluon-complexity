import GluonHardness.RetainedWordTrace
import GluonHardness.MetricCurrentEvolution

/-! Connect original-site dipole words to the actual retained metric-current limit. -/
noncomputable section
namespace Color.SelectedWordLimit
open DipoleWordBounds DepolarizationMixing RetainedGrowth AngularCurrentLimit
open RetainedWordTrace DipoleDuality MetricCurrentEvolution ColorConservation
open Filter
open scoped Topology BigOperators

def originalParents {r : ℕ} (p : ℕ → Fin r) : ∀ k : ℕ, Fin r ⊕ Fin k :=
  fun k => Sum.inl (p k)

theorem selectedIndex_original {r : ℕ} (p : ℕ → Fin r) (n : ℕ) :
    selectedIndex (originalParents p) n = oldSite r n (p n) := by
  apply Fin.ext
  have h : ∀ k (i : Fin r), (oldSite r k i).val = i.val := by
    intro k i
    induction k with
    | zero => rfl
    | succ k ih => exact ih
  exact (h n (p n)).symm

def prefixWord {r : ℕ} (p q : ℕ → Fin r) : ℕ → List (Fin r × Fin r)
  | 0 => []
  | n+1 => prefixWord p q n ++ [(p n,q n)]

theorem densityWord_append {r : ℕ} (w v : List (Fin r × Fin r)) (ρ : StateMatrix r) :
    densityWord (w++v) ρ = densityWord v (densityWord w ρ) := by
  induction w generalizing ρ with
  | nil => rfl
  | cons ij w ih => exact ih _

theorem selectedEvolution_reduced {r : ℕ} (p q : ℕ → Fin r) (ρ : StateMatrix r) (n : ℕ) :
    traceTail r n (selectedEvolution (originalParents p) (originalParents q) ρ n) =
      densityWord (prefixWord p q n) ρ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [selectedEvolution, selectedIndex_original, traceTail, traceLast_selected,
      traceTail_dipole, prefixWord, densityWord_append]
    rw [ih]
    rfl

theorem selectedEvolution_trace {r : ℕ} (p q : ℕ → Fin r) (ρ : StateMatrix r) (n : ℕ) :
    Matrix.trace (selectedEvolution (originalParents p) (originalParents q) ρ n) =
      Matrix.trace (wordObservable (prefixWord p q n) * ρ) := by
  rw [← traceTail_trace r n, selectedEvolution_reduced, word_trace_duality]

/-- The limit is taken with all emitted colors retained; only the final trace is used. -/
theorem metric_trace_word_limit {r : ℕ} (hardZ hardW : Fin r → ℂ)
    (p q : ℕ → Fin r) (ρ : StateMatrix r)
    (hρ : ∀ b, totalCharge r b*ρ = 0 ∧ ρ*totalCharge r b = 0)
    (hZ : Function.Injective hardZ) (hW : Function.Injective hardW) (n : ℕ) :
    Tendsto (fun u => Matrix.trace (((2 : ℂ)^n*u^(n*(n+1))) •
      metricEvolution hardZ hardW (originalParents p) (originalParents q) ρ n u))
      (𝓝[≠] 0) (𝓝 (Matrix.trace (wordObservable (prefixWord p q n) * ρ))) := by
  have ht := scaled_metricEvolution_tendsto hardZ hardW
    (originalParents p) (originalParents q) ρ hρ hZ hW n
  have he (x : StateConfiguration (r+n)) :=
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp ht x) x
  have hs := tendsto_finsetSum Finset.univ (fun x _ => he x)
  change Tendsto _ _ (𝓝 (Matrix.trace
    (selectedEvolution (originalParents p) (originalParents q) ρ n))) at hs
  rw [selectedEvolution_trace] at hs
  exact hs

#print axioms selectedEvolution_reduced
#print axioms selectedEvolution_trace
#print axioms metric_trace_word_limit
end Color.SelectedWordLimit
