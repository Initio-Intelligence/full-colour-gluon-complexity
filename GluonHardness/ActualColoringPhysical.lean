import GluonHardness.ActualColoringPostprocessingSemantics
import GluonHardness.ActualWordRecoverySites
import GluonHardness.EncodedColoredWordSemantics

/-! Finite actual physical-query recovery of the exact primal coloring count.
The encoded source compiler/oracle-machine complexity theorem is separate. -/
namespace SourceCountingReduction.ActualColoringPhysical
open RationalInterpolationRuntime
open Color Color.GadgetSelection Color.ColorWordReduction Color.FiniteGraphReduction
open Color.SeedColorReduction Color.MedialNetwork Color.MedialChromatic
open Color.DipoleWordBounds Color.LocalChannelPass Color.ThreeLayerTrace
open Color.PhysicalColoringRecovery Color.MixedWordOracleRecovery
set_option maxHeartbeats 2000000
attribute [local irreducible] ActualWordRecovery.recover ActualColoringPostprocessing.recover
  EncodedQueryFamily.compile EncodedQueryRecovery.query

theorem query_family_eq {m : Nat} (hm : 0<m) (σ : Equiv.Perm (Dart m))
    (mix energy precision : Fin (queryCount m) → Nat) (i : Fin (queryCount m)) :
    EncodedQueryFamily.compile
      (((queryVertices m i-4,mix i),EncodedSeedScheduleCorrect.encodeWord (queryWord (medialWiring σ) i.val)),
        (energy i,precision i))=
      List.ofFn (fun j : Fin (SeedRealCurrentRecovery.outerCount (emissionSize σ mix i)) =>
        List.ofFn (fun a : Fin (SeedRealCurrentRecovery.innerCount (emissionSize σ mix i)) =>
          EncodedQueryRecovery.query
            (ActualWordRecoverySites.parentZ (queryVertices m i) (mix i) (queryWord (medialWiring σ) i.val))
            (ActualWordRecoverySites.parentW (queryVertices m i) (mix i) (queryWord (medialWiring σ) i.val))
            (emissionSize σ mix i) (energy i) (precision i) j a)) := by
  exact ActualWordRecoverySites.queries_eq _ (queryVertices_ge_four m hm i) _ _ _ _

theorem query_admissible {m : Nat} (_hm : 0<m) (σ : Equiv.Perm (Dart m))
    (mix energy precision : Fin (queryCount m) → Nat)
    (henergy : ∀ i, wordPrecision m+SeedPhysicalRecovery.softGuard (emissionSize σ mix i)≤energy i)
    (i : Fin (queryCount m))
    (j : Fin (SeedRealCurrentRecovery.outerCount (emissionSize σ mix i)))
    (a : Fin (SeedRealCurrentRecovery.innerCount (emissionSize σ mix i))) :
    let pz := ActualWordRecoverySites.parentZ (queryVertices m i) (mix i) (queryWord (medialWiring σ) i.val)
    let pw := ActualWordRecoverySites.parentW (queryVertices m i) (mix i) (queryWord (medialWiring σ) i.val)
    let n := emissionSize σ mix i
    let q := EncodedQueryRecovery.query pz pw n (energy i) (precision i) j a
    0<q.1.1 ∧ RealSliceFiniteQuery.Admissible (EncodedPhysicalQuerySemantics.decodedMomenta q n)
      (RealSliceFiniteQuery.queryBasis pz pw (EncodedNodeRecovery.outer pz pw n j)
        (EncodedNodeRecovery.inner pz pw n j a) (energy i) n) ∧ q.2=precision i := by
  have h := EncodedQueryRecovery.query_correct
    (ActualWordRecoverySites.parentZ (queryVertices m i) (mix i) (queryWord (medialWiring σ) i.val))
    (ActualWordRecoverySites.parentW (queryVertices m i) (mix i) (queryWord (medialWiring σ) i.val))
    (emissionSize σ mix i) (wordPrecision m) (energy i) (precision i) (henergy i) j a
  exact ⟨h.1,h.2.2⟩

/-- All replies are literal valid integer fractions with relative error for the
full norm of the actual decoded query. Both finite guards are explicit. -/
theorem coloring_count {m : Nat} (hm : 0<m) (σ : Equiv.Perm (Dart m))
    (hfull : (RibbonEuler.vertexCycleCount σ : Int)-m+
      boundaryCycleCount σ (RibbonEuler.selected Finset.univ)=2*RibbonEuler.componentCount σ Finset.univ)
    (mix energy precision : Fin (queryCount m) → Nat)
    (hmix : ∀ i, wordPrecision m+mixingGuard (queryVertices m i)
      (queryWord (medialWiring σ) i.val).length≤mix i)
    (henergy : ∀ i, wordPrecision m+SeedPhysicalRecovery.softGuard (emissionSize σ mix i)≤energy i)
    (hprecision : ∀ i, wordPrecision m+SeedOracleRecovery.oracleGuard (emissionSize σ mix i)≤precision i)
    (answers : ∀ i : Fin (queryCount m), Fin (SeedRealCurrentRecovery.outerCount (emissionSize σ mix i)) →
      Fin (SeedRealCurrentRecovery.innerCount (emissionSize σ mix i)) → Fraction)
    (hvalid : ∀ i j a,(answers i j a).2≠0)
    (hrelative : ∀ i j a,
      |(value (answers i j a) : Real)-EncodedQueryRecovery.value
        (ActualWordRecoverySites.parentZ (queryVertices m i) (mix i) (queryWord (medialWiring σ) i.val))
        (ActualWordRecoverySites.parentW (queryVertices m i) (mix i) (queryWord (medialWiring σ) i.val))
        (emissionSize σ mix i) (energy i) (precision i) j a|≤
      (1/2 : Real)^(precision i)*EncodedQueryRecovery.value
        (ActualWordRecoverySites.parentZ (queryVertices m i) (mix i) (queryWord (medialWiring σ) i.val))
        (ActualWordRecoverySites.parentW (queryVertices m i) (mix i) (queryWord (medialWiring σ) i.val))
        (emissionSize σ mix i) (energy i) (precision i) j a) :
    ActualColoringPostprocessing.recover m (vertexCount σ)
      (List.ofFn (fun i => ActualWordRecovery.recover
        (ActualWordRecoverySites.input (queryVertices m i) (mix i) (energy i) (precision i)
          (queryWord (medialWiring σ) i.val) (answers i))))=
      SubdivisionInterpolation.properColoringCount (primalGraph σ) := by
  apply ActualColoringPostprocessingSemantics.coloring_count hm σ hfull mix hmix
  · intro i
    exact ActualWordRecoverySites.recover_valid _ (queryVertices_ge_four m hm i) _ _ _ _ _ (hvalid i)
  · intro i
    have h := ActualWordRecoverySites.oracle_error _ (queryVertices_ge_four m hm i)
      (mix i) (wordPrecision m) (energy i) (precision i) (queryWord (medialWiring σ) i.val)
      (henergy i) (hprecision i) (answers i) (hvalid i) (hrelative i)
    exact h

/-- Emission count for the actual executable, finite-range edge ordering. -/
def stableEmissionSize {m : Nat} (σ : Equiv.Perm (Dart m))
    (mix : Fin (queryCount m) → Nat) (i : Fin (queryCount m)) : Nat :=
  emissionCount (queryVertices m i) (mix i)
    (EncodedColoredWordSemantics.queryWord (medialWiring σ) i.val)

theorem stable_query_family_eq {m : Nat} (hm : 0<m) (σ : Equiv.Perm (Dart m))
    (mix energy precision : Fin (queryCount m) → Nat) (i : Fin (queryCount m)) :
    EncodedQueryFamily.compile
      (((queryVertices m i-4,mix i),EncodedSeedScheduleCorrect.encodeWord (EncodedColoredWordSemantics.queryWord (medialWiring σ) i.val)),
        (energy i,precision i))=
      List.ofFn (fun j : Fin (SeedRealCurrentRecovery.outerCount (stableEmissionSize σ mix i)) =>
        List.ofFn (fun a : Fin (SeedRealCurrentRecovery.innerCount (stableEmissionSize σ mix i)) =>
          EncodedQueryRecovery.query
            (ActualWordRecoverySites.parentZ (queryVertices m i) (mix i) (EncodedColoredWordSemantics.queryWord (medialWiring σ) i.val))
            (ActualWordRecoverySites.parentW (queryVertices m i) (mix i) (EncodedColoredWordSemantics.queryWord (medialWiring σ) i.val))
            (stableEmissionSize σ mix i) (energy i) (precision i) j a)) := by
  exact ActualWordRecoverySites.queries_eq _ (queryVertices_ge_four m hm i) _ _ _ _

theorem stable_query_admissible {m : Nat} (_hm : 0<m) (σ : Equiv.Perm (Dart m))
    (mix energy precision : Fin (queryCount m) → Nat)
    (henergy : ∀ i, wordPrecision m+SeedPhysicalRecovery.softGuard (stableEmissionSize σ mix i)≤energy i)
    (i : Fin (queryCount m))
    (j : Fin (SeedRealCurrentRecovery.outerCount (stableEmissionSize σ mix i)))
    (a : Fin (SeedRealCurrentRecovery.innerCount (stableEmissionSize σ mix i))) :
    let pz := ActualWordRecoverySites.parentZ (queryVertices m i) (mix i) (EncodedColoredWordSemantics.queryWord (medialWiring σ) i.val)
    let pw := ActualWordRecoverySites.parentW (queryVertices m i) (mix i) (EncodedColoredWordSemantics.queryWord (medialWiring σ) i.val)
    let n := stableEmissionSize σ mix i
    let q := EncodedQueryRecovery.query pz pw n (energy i) (precision i) j a
    0<q.1.1 ∧ RealSliceFiniteQuery.Admissible (EncodedPhysicalQuerySemantics.decodedMomenta q n)
      (RealSliceFiniteQuery.queryBasis pz pw (EncodedNodeRecovery.outer pz pw n j)
        (EncodedNodeRecovery.inner pz pw n j a) (energy i) n) ∧ q.2=precision i := by
  have h := EncodedQueryRecovery.query_correct
    (ActualWordRecoverySites.parentZ (queryVertices m i) (mix i) (EncodedColoredWordSemantics.queryWord (medialWiring σ) i.val))
    (ActualWordRecoverySites.parentW (queryVertices m i) (mix i) (EncodedColoredWordSemantics.queryWord (medialWiring σ) i.val))
    (stableEmissionSize σ mix i) (wordPrecision m) (energy i) (precision i) (henergy i) j a
  exact ⟨h.1,h.2.2⟩

/-- All replies are literal valid integer fractions with relative error for the
full norm of the actual decoded query. Both finite guards are explicit. -/
theorem stable_coloring_count {m : Nat} (hm : 0<m) (σ : Equiv.Perm (Dart m))
    (hfull : (RibbonEuler.vertexCycleCount σ : Int)-m+
      boundaryCycleCount σ (RibbonEuler.selected Finset.univ)=2*RibbonEuler.componentCount σ Finset.univ)
    (mix energy precision : Fin (queryCount m) → Nat)
    (hmix : ∀ i, wordPrecision m+mixingGuard (queryVertices m i)
      (EncodedColoredWordSemantics.queryWord (medialWiring σ) i.val).length≤mix i)
    (henergy : ∀ i, wordPrecision m+SeedPhysicalRecovery.softGuard (stableEmissionSize σ mix i)≤energy i)
    (hprecision : ∀ i, wordPrecision m+SeedOracleRecovery.oracleGuard (stableEmissionSize σ mix i)≤precision i)
    (answers : ∀ i : Fin (queryCount m), Fin (SeedRealCurrentRecovery.outerCount (stableEmissionSize σ mix i)) →
      Fin (SeedRealCurrentRecovery.innerCount (stableEmissionSize σ mix i)) → Fraction)
    (hvalid : ∀ i j a,(answers i j a).2≠0)
    (hrelative : ∀ i j a,
      |(value (answers i j a) : Real)-EncodedQueryRecovery.value
        (ActualWordRecoverySites.parentZ (queryVertices m i) (mix i) (EncodedColoredWordSemantics.queryWord (medialWiring σ) i.val))
        (ActualWordRecoverySites.parentW (queryVertices m i) (mix i) (EncodedColoredWordSemantics.queryWord (medialWiring σ) i.val))
        (stableEmissionSize σ mix i) (energy i) (precision i) j a|≤
      (1/2 : Real)^(precision i)*EncodedQueryRecovery.value
        (ActualWordRecoverySites.parentZ (queryVertices m i) (mix i) (EncodedColoredWordSemantics.queryWord (medialWiring σ) i.val))
        (ActualWordRecoverySites.parentW (queryVertices m i) (mix i) (EncodedColoredWordSemantics.queryWord (medialWiring σ) i.val))
        (stableEmissionSize σ mix i) (energy i) (precision i) j a) :
    ActualColoringPostprocessing.recover m (vertexCount σ)
      (List.ofFn (fun i => ActualWordRecovery.recover
        (ActualWordRecoverySites.input (queryVertices m i) (mix i) (energy i) (precision i)
          (EncodedColoredWordSemantics.queryWord (medialWiring σ) i.val) (answers i))))=
      SubdivisionInterpolation.properColoringCount (primalGraph σ) := by
  have hmixed : ∀ i, wordPrecision m+mixingGuard (queryVertices m i)
      (ThreeLayerTrace.queryWord (medialWiring σ) i.val).length≤mix i := by
    intro i
    simpa only [EncodedColoredWordSemantics.queryWord_length,ThreeLayerTrace.queryWord_length] using hmix i
  apply ActualColoringPostprocessingSemantics.coloring_count hm σ hfull mix hmixed
  · intro i
    exact ActualWordRecoverySites.recover_valid _ (queryVertices_ge_four m hm i) _ _ _ _ _ (hvalid i)
  · intro i
    have h := ActualWordRecoverySites.oracle_error _ (queryVertices_ge_four m hm i)
      (mix i) (wordPrecision m) (energy i) (precision i) (EncodedColoredWordSemantics.queryWord (medialWiring σ) i.val)
      (henergy i) (hprecision i) (answers i) (hvalid i) (hrelative i)
    simpa only [mixedValue,EncodedColoredWordSemantics.queryWord_observable_eq,querySeed] using h

#print axioms query_admissible
#print axioms query_family_eq
#print axioms coloring_count
#print axioms stable_query_admissible
#print axioms stable_query_family_eq
#print axioms stable_coloring_count
end SourceCountingReduction.ActualColoringPhysical
