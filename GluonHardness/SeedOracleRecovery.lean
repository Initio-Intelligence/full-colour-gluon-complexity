import GluonHardness.SeedPhysicalRecovery
import GluonHardness.MultiSoftOraclePrecision
import GluonHardness.RealSliceFiniteQuery

/-! Analytic selected-current recovery from relative answers to finitely many
admissible full tree-norm queries. Node/compiler runtime is not asserted here. -/
noncomputable section
namespace Color.SeedOracleRecovery
open FourGluonSeed SeedAngularCurrent RealSliceCurrent SeedRealCurrentRecovery
open SeedPhysicalRecovery MultiSoftOraclePrecision RealSliceFiniteQuery

def oracleGuard (n : ℕ) : ℕ := totalGuard n+1+normGuard n (directionBits n) 0
def rawValue (parentZ parentW : ∀ k : ℕ, Fin 4 ⊕ Fin k) (n j s k : ℕ) : ℝ :=
  TreeInclusiveObservable.squaredNorm (queryMomenta parentZ parentW j s k n)
    (queryBasis parentZ parentW j s k n) 0
def rescaleAnswer (n k : ℕ) (y : ℝ) : ℂ := ((((1/2 : ℝ)^k)^(n*(n+1))*y/mass : ℝ) : ℂ)

theorem exists_recovery (parentZ parentW : ∀ k : ℕ, Fin 4 ⊕ Fin k) (n L k p : ℕ)
    (hk : L+softGuard n ≤ k) (hp : L+oracleGuard n ≤ p) :
    ∃ j : Fin (outerCount n) → ℕ, ∃ s : Fin (outerCount n) → Fin (innerCount n) → ℕ,
      Function.Injective j ∧ (∀ i, j i ≤ 2*outerCount n) ∧
      (∀ i r, s i r ≤ 2*innerCount n) ∧ (∀ i, Function.Injective (s i)) ∧
      (∀ i r, Admissible (queryMomenta parentZ parentW (j i) (s i r) k n)
        (queryBasis parentZ parentW (j i) (s i r) k n)) ∧
      (∀ i r, ∃ (d : ℤ) (z : Fin (4+n) → Fin 4 → ℤ),
        0<d ∧ d≤(2 : ℤ)^MultiSoftRationalEncoding.encodingHeight n k (directionBits n) ∧
        (∀ a μ, |z a μ|≤(2 : ℤ)^MultiSoftRationalEncoding.encodingHeight n k (directionBits n)) ∧
        (∀ a,RationalRecoilBridge.realify (fun μ => (z a μ : ℚ)/(d : ℚ))=
          queryMomenta parentZ parentW (j i) (s i r) k n a)) ∧
      ∀ answers : Fin (outerCount n) → Fin (innerCount n) → ℝ,
        (∀ i r, |answers i r-rawValue parentZ parentW n (j i) (s i r) k| ≤
          (1/2 : ℝ)^p*rawValue parentZ parentW n (j i) (s i r) k) →
        ‖recovered parentZ parentW n j (fun i r => (s i r : ℂ))
            (fun i r => rescaleAnswer n k (answers i r))-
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
  have hkg : L+totalGuard n+1+MultiSoftAmplitudePrecision.precisionGuard n
      (RealSliceDirectionControl.directionGuard n (2*outerCount n) (2*innerCount n)) 0 ≤ k := by
    unfold softGuard directionBits at hk
    omega
  have hpg : L+totalGuard n+1+normGuard n
      (RealSliceDirectionControl.directionGuard n (2*outerCount n) (2*innerCount n)) 0 ≤ p := by
    unfold oracleGuard directionBits at hp
    omega
  refine ⟨j,s,hj,hjbound,hs,hsi,?_,?_,?_⟩
  · intro i r
    exact query_admissible parentZ parentW n (j i) (2*outerCount n) (s i r) (2*innerCount n)
      (L+totalGuard n+1) k (hjbound i) (hs i r) (hsl i r) hkg
  · intro i r
    exact query_rational parentZ parentW n (j i) (2*outerCount n) (s i r) (2*innerCount n)
      (L+totalGuard n+1) k (hjbound i) (hs i r) hkg
  · intro answers ha
    rw [hn] at hrec
    apply hrec
    intro i r
    exact actual_grid_oracle_error parentZ parentW n (j i) (2*outerCount n) (s i r)
      (2*innerCount n) (L+totalGuard n) k p (hjbound i) (hs i r) (hsl i r)
      hkg hpg (answers i r) (ha i r)

#print axioms exists_recovery
end Color.SeedOracleRecovery
