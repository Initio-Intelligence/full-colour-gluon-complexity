import GluonHardness.GaussianRecoveryFunctional
import GluonHardness.EncodedCurrentDenominatorSemantics

/-! The executable noisy interpolation uses the actual physical denominator
weights, with no supplied denominator oracle or true-polynomial sample premise. -/
namespace SourceCountingReduction.ActualInnerRecovery
open GaussianInterpolationRuntime GaussianRecoveryRuntime GaussianRecoveryFunctional
open EncodedCurrentDenominator EncodedParentCoordinates EncodedParentHierarchy
open Color Color.SeedAngularCurrent Color.RealSliceCurrent
open Color.EncodedCurrentDenominatorSemantics

 theorem value_bridge (z : GaussianInterpolationRuntime.GaussianFraction) :
    complexValue z=fractionValue z := by
  simp [complexValue,RationalInterpolationRuntime.value,fractionValue]

abbrev Input := ((List Nat × List Nat) × (Nat × Int)) × List (Int × GaussianInterpolationRuntime.GaussianFraction)

def recover (input : Input) : GaussianInterpolationRuntime.GaussianFraction :=
  weightedAtI (input.2.map (fun r =>
    (r.1,(innerFraction input.1.1.1 input.1.1.2 input.1.2.1 input.1.2.2 r.1,r.2))))
    (outerFraction input.1.1.1 input.1.1.2 input.1.2.1 input.1.2.2)

theorem recover_correct (pz pw : ∀ k, Fin 4 ⊕ Fin k) (n : Nat) (x : Int)
    (nodes : Fin (sampleCount 4 n) → Int)
    (values : Fin (sampleCount 4 n) → GaussianInterpolationRuntime.GaussianFraction)
    (hi : Function.Injective nodes) (hv : ∀ i,Valid (values i))
    (hl : outerLegal (parentList pz n) (parentList pw n) n x=true) :
    complexValue (recover (((parentList pz n,parentList pw n),(n,x)),
      List.ofFn (fun i => (nodes i,values i))))=
      Color.RealSliceCurrent.recovered (Zpath hardZ hardW pz pw (x : ℂ))
        (Wpath hardZ hardW pz pw (x : ℂ)) n (fun i => (nodes i : ℂ))
        (fun i => complexValue (values i)) := by
  unfold recover
  simp only [List.map_ofFn,Function.comp_def]
  rw [weightedAtI_correct (by unfold sampleCount; omega) nodes
    (fun i => innerFraction (parentList pz n) (parentList pw n) n x (nodes i)) values
    (outerFraction (parentList pz n) (parentList pw n) n x) hi
    (fun i => innerFraction_valid _ _ _ _ _) hv (outerFraction_valid _ _ _ _)
    (by rw [value_bridge]; exact outerFraction_ne_zero pz pw n x hl)]
  simp only [value_bridge,innerFraction_correct,at_I_correct,Color.RealSliceCurrent.recovered]


theorem recover_valid (pz pw : ∀ k, Fin 4 ⊕ Fin k) (n : Nat) (x : Int)
    {m : Nat} (nodes : Fin m → Int)
    (values : Fin m → GaussianInterpolationRuntime.GaussianFraction)
    (hv : ∀ i,Valid (values i))
    (hl : outerLegal (parentList pz n) (parentList pw n) n x=true) :
    Valid (recover (((parentList pz n,parentList pw n),(n,x)),
      List.ofFn (fun i => (nodes i,values i)))) := by
  unfold recover
  simp only [List.map_ofFn,Function.comp_def]
  rw [weightedAtI,weightedSamples_ofFn]
  apply divide_valid
  · exact gaussianAtI_functional_valid nodes _ (fun i => multiply_valid _ _
      (innerFraction_valid _ _ _ _ _) (hv i))
  · exact outerFraction_valid _ _ _ _
  · rw [value_bridge]
    exact outerFraction_ne_zero pz pw n x hl

#print axioms recover_valid

#print axioms recover_correct
end SourceCountingReduction.ActualInnerRecovery
