import GluonHardness.SeedRealCurrentRecovery
import GluonHardness.RealSliceSamplePrecision

/-! Both interpolation stages now use literal finite-energy physical tree sums.
This is an analytic recovery theorem; executable node search/runtime is separate. -/
noncomputable section
namespace Color.SeedPhysicalRecovery
open FourGluonSeed SeedAngularCurrent RealSliceCurrent SeedRealCurrentRecovery
open RealSliceChannelUnits RealSlicePhysicalBasis RealSliceMetricPrecision RealSliceDirectionControl

def directionBits (n : ℕ) : ℕ := directionGuard n (2*outerCount n) (2*innerCount n)
def softGuard (n : ℕ) : ℕ := totalGuard n+1+MultiSoftAmplitudePrecision.precisionGuard n (directionBits n) 0

def physicalValue (parentZ parentW : ∀ k : ℕ, Fin 4 ⊕ Fin k) (n j s k : ℕ) : ℂ :=
  (sample (softDirections parentZ parentW j s n) (softBasis parentZ parentW j s n) ((1/2 : ℝ)^k) : ℂ)

theorem exists_recovery (parentZ parentW : ∀ k : ℕ, Fin 4 ⊕ Fin k) (n L k : ℕ)
    (hk : L+softGuard n ≤ k) :
    ∃ j : Fin (outerCount n) → ℕ, ∃ s : Fin (outerCount n) → Fin (innerCount n) → ℕ,
      Function.Injective j ∧ (∀ i, j i ≤ 2*outerCount n) ∧
      (∀ i r, s i r ≤ 2*innerCount n) ∧
      (∀ i, Function.Injective (s i)) ∧
      (∀ i r, PolynomialCurrentPath.Legal (Zpath hardZ hardW parentZ parentW (j i))
        (Wpath hardZ hardW parentZ parentW (j i)) n (s i r)) ∧
      ∀ values : Fin (outerCount n) → Fin (innerCount n) → ℂ,
        (∀ i r, ‖values i r-physicalValue parentZ parentW n (j i) (s i r) k‖ ≤
          (1/2 : ℝ)^(L+totalGuard n+1)) →
        ‖recovered parentZ parentW n j (fun i r => (s i r : ℂ)) values-
          Matrix.trace (AngularCurrentLimit.selectedEvolution parentZ parentW seed n)‖ ≤ (1/2 : ℝ)^L := by
  obtain ⟨j,hj,hjbound,_,nodes,hinj,hlegal,hnat,hrec⟩ :=
    SeedRealCurrentRecovery.exists_recovery parentZ parentW n L
  choose s hs hcast using hnat
  have hn : nodes=(fun i r => (s i r : ℂ)) := by funext i r; exact hcast i r
  have hsi (i : Fin (outerCount n)) : Function.Injective (s i) := by
    intro a b hab
    apply hinj i
    rw [hcast i a,hcast i b,hab]
  have hsl (i : Fin (outerCount n)) (r : Fin (innerCount n)) :
      PolynomialCurrentPath.Legal (Zpath hardZ hardW parentZ parentW (j i))
        (Wpath hardZ hardW parentZ parentW (j i)) n (s i r) := by
    rw [← hcast i r]
    exact hlegal i r
  refine ⟨j,s,hj,hjbound,hs,hsi,hsl,?_⟩
  intro values hv
  rw [hn] at hrec
  apply hrec values
  intro i r
  have he := RealSliceSamplePrecision.sample_error parentZ parentW n (j i) (2*outerCount n)
    (s i r) (2*innerCount n) (L+totalGuard n+1) k (hjbound i) (hs i r) (hsl i r)
    (by unfold softGuard directionBits at hk; omega)
  calc
    _ ≤ ‖values i r-physicalValue parentZ parentW n (j i) (s i r) k‖+
        ‖physicalValue parentZ parentW n (j i) (s i r) k-
          Matrix.trace (PolynomialCurrentPath.metric (Zpath hardZ hardW parentZ parentW (j i))
            (Wpath hardZ hardW parentZ parentW (j i)) seed (s i r : ℂ) n)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (1/2 : ℝ)^(L+totalGuard n+1)+(1/2 : ℝ)^(L+totalGuard n+1) := add_le_add (hv i r) he
    _ = (1/2 : ℝ)^(L+totalGuard n) := by rw [pow_succ]; ring

#print axioms exists_recovery
end Color.SeedPhysicalRecovery
