import GluonHardness.ActualInnerRecovery
import GluonHardness.EncodedCurrentTrailingSemantics

namespace SourceCountingReduction.ActualOuterRecovery
open GaussianInterpolationRuntime GaussianRecoveryRuntime GaussianRecoveryFunctional
open EncodedCurrentDenominator EncodedCurrentTrailing EncodedParentHierarchy
open Color Color.SeedAngularCurrent Color.EncodedCurrentTrailingSemantics
open Color.EncodedCurrentDenominatorSemantics ActualInnerRecovery

abbrev Input := ((List Nat × List Nat) × Nat) × List (Int × GaussianInterpolationRuntime.GaussianFraction)

def recover (x : Input) : GaussianInterpolationRuntime.GaussianFraction :=
  multiply (recoveryScale x.1.1.1 x.1.1.2 x.1.2)
    (weightedCoefficient (residualOrder x.1.1.1 x.1.1.2 x.1.2)
      (x.2.map (fun r => (r.1,(outerFraction x.1.1.1 x.1.1.2 x.1.2 r.1,r.2)))))

theorem weighted_valid {m : Nat} (k : Nat) (nodes : Fin m → Int)
    (weights values : Fin m → GaussianInterpolationRuntime.GaussianFraction)
    (hw : ∀ i,Valid (weights i)) (hv : ∀ i,Valid (values i)) :
    Valid (weightedCoefficient k (List.ofFn (fun i => (nodes i,(weights i,values i))))) := by
  rw [weightedCoefficient,weightedSamples_ofFn]
  constructor
  · apply IntegerCoefficientRuntime.coefficient_den_ne_zero
    intro s hs
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hs
    exact (multiply_valid _ _ (hw i) (hv i)).1
  · apply IntegerCoefficientRuntime.coefficient_den_ne_zero
    intro s hs
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hs
    exact (multiply_valid _ _ (hw i) (hv i)).2

theorem recover_correct (pz pw : ∀ k, Fin 4 ⊕ Fin k) (n : Nat)
    (nodes : Fin (CurrentInterpolation.sampleCount 4 n) → Int)
    (values : Fin (CurrentInterpolation.sampleCount 4 n) → GaussianInterpolationRuntime.GaussianFraction)
    (hi : Function.Injective nodes) (hv : ∀ i,Valid (values i)) :
    complexValue (recover (((parentList pz n,parentList pw n),n),
      List.ofFn (fun i => (nodes i,values i))))=
      CurrentApproximation.recovered pz pw n (fun i => (nodes i : Complex))
        (fun i => complexValue (values i)) := by
  unfold recover
  simp only [List.map_ofFn,Function.comp_def]
  rw [multiply_correct _ _ (recoveryScale_valid pz pw n)
    (weighted_valid _ nodes _ values (fun i => outerFraction_valid _ _ _ _) hv)]
  rw [weightedCoefficient_correct (by unfold CurrentInterpolation.sampleCount; omega)
    _ nodes _ values hi (fun i => outerFraction_valid _ _ _ _) hv]
  simp only [value_bridge,outerFraction_correct]
  exact recovery_functional pz pw n _ _

theorem recover_valid (pz pw : ∀ k, Fin 4 ⊕ Fin k) (n : Nat)
    {m : Nat} (nodes : Fin m → Int) (values : Fin m → GaussianInterpolationRuntime.GaussianFraction)
    (hv : ∀ i,Valid (values i)) :
    Valid (recover (((parentList pz n,parentList pw n),n),List.ofFn (fun i => (nodes i,values i)))) := by
  unfold recover
  simp only [List.map_ofFn,Function.comp_def]
  exact multiply_valid _ _ (recoveryScale_valid pz pw n)
    (weighted_valid _ nodes _ values (fun i => outerFraction_valid _ _ _ _) hv)

#print axioms recover_valid
#print axioms weighted_valid
#print axioms recover_correct
end SourceCountingReduction.ActualOuterRecovery
