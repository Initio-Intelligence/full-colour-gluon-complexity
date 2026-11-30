import GluonHardness.SeedOracleRecovery

/-! Recovery at any bounded legal node arrays, rather than existentially chosen
arrays. This allows the deterministic bounded scans to use the same error guard. -/
noncomputable section
namespace Color.SeedSpecifiedRecovery
open SeedRealCurrentRecovery SeedAngularCurrent RealSliceCurrent SeedPhysicalRecovery
open SeedOracleRecovery

theorem current_error (pz pw : ∀ k, Fin 4 ⊕ Fin k) (n L : ℕ)
    (j : Fin (outerCount n) → ℕ)
    (s : Fin (outerCount n) → Fin (innerCount n) → ℕ)
    (hj : Function.Injective j) (hjb : ∀ i,j i≤2*outerCount n)
    (hjl : ∀ i,MetricCurrentEvolution.Legal hardZ hardW pz pw n (j i : ℂ))
    (hs : ∀ i,Function.Injective (s i)) (hsb : ∀ i a,s i a≤2*innerCount n)
    (hsl : ∀ i a,PolynomialCurrentPath.Legal (Zpath hardZ hardW pz pw (j i))
      (Wpath hardZ hardW pz pw (j i)) n (s i a : ℂ))
    (values : Fin (outerCount n) → Fin (innerCount n) → ℂ)
    (hv : ∀ i a, ‖values i a-Matrix.trace (PolynomialCurrentPath.metric
      (Zpath hardZ hardW pz pw (j i)) (Wpath hardZ hardW pz pw (j i))
      FourGluonSeed.seed (s i a : ℂ) n)‖≤(1/2 : ℝ)^(L+totalGuard n)) :
    ‖recovered pz pw n j (fun i a => (s i a : ℂ)) values-
      Matrix.trace (AngularCurrentLimit.selectedEvolution pz pw FourGluonSeed.seed n)‖≤(1/2 : ℝ)^L := by
  apply SeedCurrentRecovery.recovered_error_explicit pz pw FourGluonSeed.seed n
    ColorConservation.seed_color_conservation (fun i => (j i : ℂ)) _
    (by intro a b hab; apply hj; dsimp only at hab; exact_mod_cast hab) hjl (fun i => ⟨j i,hjb i,rfl⟩)
    L (L+SeedCurrentRecovery.totalGuard n) le_rfl
  intro i
  apply RealSliceApproximation.recovered_error pz pw n (j i) (2*outerCount n)
    (hjb i) (hjl i) (fun a => (s i a : ℂ)) (values i)
    (by intro a b hab; apply hs i; dsimp only at hab; exact_mod_cast hab) (hsl i)
    (fun a => ⟨s i a,hsb i a,rfl⟩)
    (L+SeedCurrentRecovery.totalGuard n) (L+totalGuard n)
    (by unfold totalGuard; omega)
  exact hv i

theorem oracle_error (pz pw : ∀ k, Fin 4 ⊕ Fin k) (n L k p : ℕ)
    (j : Fin (outerCount n) → ℕ)
    (s : Fin (outerCount n) → Fin (innerCount n) → ℕ)
    (hj : Function.Injective j) (hjb : ∀ i,j i≤2*outerCount n)
    (hjl : ∀ i,MetricCurrentEvolution.Legal hardZ hardW pz pw n (j i : ℂ))
    (hs : ∀ i,Function.Injective (s i)) (hsb : ∀ i a,s i a≤2*innerCount n)
    (hsl : ∀ i a,PolynomialCurrentPath.Legal (Zpath hardZ hardW pz pw (j i))
      (Wpath hardZ hardW pz pw (j i)) n (s i a : ℂ))
    (hk : L+softGuard n≤k) (hp : L+oracleGuard n≤p)
    (answers : Fin (outerCount n) → Fin (innerCount n) → ℝ)
    (ha : ∀ i a, |answers i a-rawValue pz pw n (j i) (s i a) k|≤
      (1/2 : ℝ)^p*rawValue pz pw n (j i) (s i a) k) :
    ‖recovered pz pw n j (fun i a => (s i a : ℂ))
      (fun i a => rescaleAnswer n k (answers i a))-
      Matrix.trace (AngularCurrentLimit.selectedEvolution pz pw FourGluonSeed.seed n)‖≤(1/2 : ℝ)^L := by
  apply current_error pz pw n L j s hj hjb hjl hs hsb hsl
  intro i a
  exact MultiSoftOraclePrecision.actual_grid_oracle_error pz pw n
    (j i) (2*outerCount n) (s i a) (2*innerCount n) (L+totalGuard n) k p
    (hjb i) (hsb i a) (hsl i a)
    (by unfold softGuard directionBits at hk; omega)
    (by unfold oracleGuard directionBits at hp; omega) (answers i a) (ha i a)

#print axioms current_error
#print axioms oracle_error
end Color.SeedSpecifiedRecovery
