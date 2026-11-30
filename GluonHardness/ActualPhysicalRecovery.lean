import GluonHardness.ActualGridRecoveryRuntime
import GluonHardness.EncodedQueryRecovery
import GluonHardness.EncodedOracleRescalingSemantics

/-! Literal executable recovery with the physical relative-oracle error bound. -/
namespace SourceCountingReduction.ActualPhysicalRecovery
open ActualGridRecovery GaussianInterpolationRuntime RationalInterpolationRuntime
open EncodedParentHierarchy Color

theorem outer_eq (pz pw : ∀ k,Fin 4 ⊕ Fin k) (n : Nat) :
    ActualGridRecovery.outer pz pw n=EncodedNodeRecovery.outer pz pw n := by
  funext i
  rfl

theorem inner_eq (pz pw : ∀ k,Fin 4 ⊕ Fin k) (n : Nat) :
    ActualGridRecovery.inner pz pw n=EncodedNodeRecovery.inner pz pw n := by
  funext i a
  rfl

theorem scaled_physical (n k : Nat) (y : Fraction) :
    complexValue (scaled n k y)=SeedOracleRecovery.rescaleAnswer n k (value y : Real) := by
  have h := EncodedOracleRescalingSemantics.rescale_correct n k y
  simpa [scaled,complexValue,value] using h

theorem recovered_eq (pz pw : ∀ k,Fin 4 ⊕ Fin k) (n k : Nat)
    (answers : Fin (SeedRealCurrentRecovery.outerCount n) →
      Fin (SeedRealCurrentRecovery.innerCount n) → Fraction)
    (hv : ∀ i a,(answers i a).2≠0) :
    complexValue (ActualGridRecovery.recover (((parentList pz n,parentList pw n),(n,k)),
      List.ofFn (fun i => List.ofFn (answers i))))=
      EncodedQueryRecovery.recovered pz pw n k (fun i a => (value (answers i a) : Real)) := by
  rw [ActualGridRecovery.recover_correct pz pw n k answers hv]
  simp only [outer_eq,inner_eq,scaled_physical,EncodedQueryRecovery.recovered]

theorem oracle_error (pz pw : ∀ k,Fin 4 ⊕ Fin k) (n L k p : Nat)
    (hk : L+SeedPhysicalRecovery.softGuard n≤k)
    (hp : L+SeedOracleRecovery.oracleGuard n≤p)
    (answers : Fin (SeedRealCurrentRecovery.outerCount n) →
      Fin (SeedRealCurrentRecovery.innerCount n) → Fraction)
    (hv : ∀ i a,(answers i a).2≠0)
    (ha : ∀ i a, |(value (answers i a) : Real)-EncodedQueryRecovery.value pz pw n k p i a|≤
      (1/2 : Real)^p*EncodedQueryRecovery.value pz pw n k p i a) :
    ‖complexValue (ActualGridRecovery.recover (((parentList pz n,parentList pw n),(n,k)),
      List.ofFn (fun i => List.ofFn (answers i))))-
      Matrix.trace (AngularCurrentLimit.selectedEvolution pz pw FourGluonSeed.seed n)‖≤(1/2 : Real)^L := by
  rw [recovered_eq pz pw n k answers hv]
  exact EncodedQueryRecovery.oracle_error pz pw n L k p hk hp _ ha

#print axioms outer_eq
#print axioms inner_eq
#print axioms scaled_physical
#print axioms recovered_eq
#print axioms oracle_error
end SourceCountingReduction.ActualPhysicalRecovery
