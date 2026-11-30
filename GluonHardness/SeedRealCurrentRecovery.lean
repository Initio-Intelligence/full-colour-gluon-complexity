import GluonHardness.SeedCurrentRecovery
import GluonHardness.RealSliceApproximation
import GluonHardness.RealSliceRationalDirections

/-! Compose both finite interpolation stages using only real-slice current samples.
The input samples are current traces, not yet physical amplitude oracle outputs. -/
noncomputable section
namespace Color.SeedRealCurrentRecovery
open SeedAngularCurrent RealSliceCurrent

def outerCount (n : ℕ) := CurrentInterpolation.sampleCount 4 n
def innerCount (n : ℕ) := RealSliceCurrent.sampleCount 4 n
def totalGuard (n : ℕ) := SeedCurrentRecovery.totalGuard n +
  RealSliceApproximation.guard n (2*outerCount n)

def recovered (parentZ parentW : ∀ k : ℕ, Fin 4 ⊕ Fin k) (n : ℕ)
    (j : Fin (outerCount n) → ℕ)
    (nodes values : Fin (outerCount n) → Fin (innerCount n) → ℂ) : ℂ :=
  CurrentApproximation.recovered parentZ parentW n (fun i => (j i : ℂ)) (fun i =>
    RealSliceCurrent.recovered (Zpath hardZ hardW parentZ parentW (j i))
      (Wpath hardZ hardW parentZ parentW (j i)) n (nodes i) (values i))

theorem exists_recovery (parentZ parentW : ∀ k : ℕ, Fin 4 ⊕ Fin k) (n L : ℕ) :
    ∃ j : Fin (outerCount n) → ℕ,
      Function.Injective j ∧ (∀ i, j i ≤ 2*outerCount n) ∧
      (∀ i, MetricCurrentEvolution.Legal hardZ hardW parentZ parentW n (j i : ℂ)) ∧
      ∃ nodes : Fin (outerCount n) → Fin (innerCount n) → ℂ,
        (∀ i, Function.Injective (nodes i)) ∧
        (∀ i r, PolynomialCurrentPath.Legal (Zpath hardZ hardW parentZ parentW (j i))
          (Wpath hardZ hardW parentZ parentW (j i)) n (nodes i r)) ∧
        (∀ i r, ∃ s : ℕ, s ≤ 2*innerCount n ∧ nodes i r = (s : ℂ)) ∧
        ∀ values : Fin (outerCount n) → Fin (innerCount n) → ℂ,
          (∀ i r, ‖values i r - Matrix.trace (PolynomialCurrentPath.metric
            (Zpath hardZ hardW parentZ parentW (j i))
            (Wpath hardZ hardW parentZ parentW (j i))
            FourGluonSeed.seed (nodes i r) n)‖ ≤ (1/2 : ℝ)^(L+totalGuard n)) →
          ‖recovered parentZ parentW n j nodes values -
            Matrix.trace (AngularCurrentLimit.selectedEvolution parentZ parentW FourGluonSeed.seed n)‖ ≤
              (1/2 : ℝ)^L := by
  obtain ⟨outer,ho,hl,hn,hrecover⟩ := SeedCurrentRecovery.exists_seed_recovery_nodes parentZ parentW n L
  choose j hj hcast using hn
  have hinj : Function.Injective j := by
    intro a b hab
    apply ho
    rw [hcast a,hcast b,hab]
  have hlegal (i) : MetricCurrentEvolution.Legal hardZ hardW parentZ parentW n (j i : ℂ) := by
    rw [← hcast i]
    exact hl i
  have hinner (i : Fin (outerCount n)) :=
    RealSliceApproximation.exists_approximate_real_slice_nodes parentZ parentW n (j i)
      (2*outerCount n) (L+SeedCurrentRecovery.totalGuard n) (hj i) (hlegal i)
  choose nodes hi hli hni hri using hinner
  refine ⟨j,hinj,hj,hlegal,nodes,hi,hli,hni,?_⟩
  intro values hv
  have houter : outer = fun i => (j i : ℂ) := funext hcast
  have he := hrecover (fun i => RealSliceCurrent.recovered
    (Zpath hardZ hardW parentZ parentW (j i)) (Wpath hardZ hardW parentZ parentW (j i))
      n (nodes i) (values i))
  rw [houter] at he
  apply he
  intro i
  apply hri i (values i)
  intro r
  simpa only [totalGuard,Nat.add_assoc] using hv i r

theorem query_count (n : ℕ) :
    outerCount n * innerCount n =
      (2*(4+n)*n*(n+1)+1)*(2*(4+n)*n+1) := by
  rfl

#print axioms exists_recovery
#print axioms query_count
end Color.SeedRealCurrentRecovery
