import GluonHardness.ActualPrimalRecovery
import GluonHardness.ActualColoringPhysical
import GluonHardness.EncodedPrimalQueriesSemantics

namespace SourceCountingReduction.ActualPrimalRecoverySemantics
open RationalInterpolationRuntime ActualPrimalRecovery
open Color Color.GadgetSelection Color.ColorWordReduction Color.MedialNetwork Color.MedialChromatic
open Color.EncodedPrimalQueriesSemantics Color.EncodedMedialTableSemantics
set_option maxHeartbeats 2000000
attribute [local irreducible] ActualWordRecovery.recover ActualColoringPostprocessing.recover
  EncodedQueryRecovery.query

theorem recover_eq {m : Nat} (σ : Equiv.Perm (Dart m)) (v : Nat)
    (answers : ∀ i : Fin (queryCount m),
      Fin (SeedRealCurrentRecovery.outerCount (actualEmissions σ i.val)) →
      Fin (SeedRealCurrentRecovery.innerCount (actualEmissions σ i.val)) → Fraction) :
    recover (((m,rotationTable σ),v),List.ofFn (fun i => List.ofFn (fun j => List.ofFn (answers i j))))=
      ActualColoringPostprocessing.recover m v (List.ofFn (fun i =>
        ActualWordRecovery.recover (ActualWordRecoverySites.input (EncodedPrimalQueries.sites m i.val)
          (actualMix σ i.val) (actualEnergy σ i.val) (actualPrecision σ i.val)
          (actualWord σ i.val) (answers i)))) := by
  unfold recover
  rw [wordValues_of_length _ _ _ (queryCount_eq m)]
  congr 1
  apply congrArg List.ofFn
  funext i
  rw [parameters_eq]
  rfl

/-- A full literal response rectangle with valid relative answers yields the
exact primal count. All mixing and precision parameters are the compiler's
explicit values; the unary vertex count is part of the source representation. -/
theorem coloring_count {m : Nat} (hm : 0<m) (σ : Equiv.Perm (Dart m))
    (hfull : (RibbonEuler.vertexCycleCount σ : Int)-m+
      boundaryCycleCount σ (RibbonEuler.selected Finset.univ)=2*RibbonEuler.componentCount σ Finset.univ)
    (answers : ∀ i : Fin (queryCount m),
      Fin (SeedRealCurrentRecovery.outerCount (actualEmissions σ i.val)) →
      Fin (SeedRealCurrentRecovery.innerCount (actualEmissions σ i.val)) → Fraction)
    (hvalid : ∀ i j a,(answers i j a).2≠0)
    (hrelative : ∀ i j a,
      |(value (answers i j a) : Real)-EncodedQueryRecovery.value
        (ActualWordRecoverySites.parentZ (EncodedPrimalQueries.sites m i.val) (actualMix σ i.val) (actualWord σ i.val))
        (ActualWordRecoverySites.parentW (EncodedPrimalQueries.sites m i.val) (actualMix σ i.val) (actualWord σ i.val))
        (actualEmissions σ i.val) (actualEnergy σ i.val) (actualPrecision σ i.val) j a|≤
      (1/2 : Real)^(actualPrecision σ i.val)*EncodedQueryRecovery.value
        (ActualWordRecoverySites.parentZ (EncodedPrimalQueries.sites m i.val) (actualMix σ i.val) (actualWord σ i.val))
        (ActualWordRecoverySites.parentW (EncodedPrimalQueries.sites m i.val) (actualMix σ i.val) (actualWord σ i.val))
        (actualEmissions σ i.val) (actualEnergy σ i.val) (actualPrecision σ i.val) j a) :
    recover (((m,rotationTable σ),vertexCount σ),
      List.ofFn (fun i => List.ofFn (fun j => List.ofFn (answers i j))))=
      SubdivisionInterpolation.properColoringCount (primalGraph σ) := by
  rw [recover_eq]
  exact ActualColoringPhysical.stable_coloring_count hm σ hfull
    (fun i => actualMix σ i.val) (fun i => actualEnergy σ i.val) (fun i => actualPrecision σ i.val)
    (fun _ => le_refl _) (fun _ => le_refl _) (fun _ => le_refl _) answers hvalid hrelative

#print axioms recover_eq
#print axioms coloring_count
end SourceCountingReduction.ActualPrimalRecoverySemantics
