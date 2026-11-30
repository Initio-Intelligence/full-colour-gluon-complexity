import GluonHardness.EncodedPrimalQueriesSemantics
import GluonHardness.ActualWordRecoverySites

namespace SourceCountingReduction.PrimalQuerySemantics
open Color Color.MedialNetwork Color.EncodedMedialTableSemantics Color.EncodedPrimalQueriesSemantics
set_option maxHeartbeats 1000000
attribute [local irreducible] EncodedQueryFamily.compile EncodedQueryRecovery.query

noncomputable def query {m : Nat} (σ : Equiv.Perm (Dart m)) (i : Nat)
    (j : Fin (SeedRealCurrentRecovery.outerCount (actualEmissions σ i)))
    (a : Fin (SeedRealCurrentRecovery.innerCount (actualEmissions σ i))) : SharedPhysicalQuery.Query :=
  EncodedQueryRecovery.query
    (ActualWordRecoverySites.parentZ (EncodedPrimalQueries.sites m i) (actualMix σ i) (actualWord σ i))
    (ActualWordRecoverySites.parentW (EncodedPrimalQueries.sites m i) (actualMix σ i) (actualWord σ i))
    (actualEmissions σ i) (actualEnergy σ i) (actualPrecision σ i) j a

theorem family_eq {m : Nat} (hm : 0<m) (σ : Equiv.Perm (Dart m)) (i : Nat) :
    EncodedPrimalQueries.family (m,rotationTable σ) i =
      List.ofFn (fun j : Fin (SeedRealCurrentRecovery.outerCount (actualEmissions σ i)) =>
        List.ofFn (fun a : Fin (SeedRealCurrentRecovery.innerCount (actualEmissions σ i)) => query σ i j a)) := by
  unfold EncodedPrimalQueries.family
  rw [parameters_eq]
  exact ActualWordRecoverySites.queries_eq _ (sites_ge_four hm i) _ _ _ _

theorem compile_eq {m : Nat} (hm : 0<m) (σ : Equiv.Perm (Dart m)) :
    EncodedPrimalQueries.compile (m,rotationTable σ)=
      List.ofFn (fun i : Fin (GadgetSelection.queryCount m) =>
        List.ofFn (fun j : Fin (SeedRealCurrentRecovery.outerCount (actualEmissions σ i.val)) =>
          List.ofFn (fun a : Fin (SeedRealCurrentRecovery.innerCount (actualEmissions σ i.val)) =>
            query σ i.val j a))) := by
  rw [compile_eq_ofFn]
  apply congrArg List.ofFn
  funext i
  exact family_eq hm σ i.val

theorem query_correct {m : Nat} (σ : Equiv.Perm (Dart m)) (i : Nat)
    (j : Fin (SeedRealCurrentRecovery.outerCount (actualEmissions σ i)))
    (a : Fin (SeedRealCurrentRecovery.innerCount (actualEmissions σ i))) :
    let pz := ActualWordRecoverySites.parentZ (EncodedPrimalQueries.sites m i) (actualMix σ i) (actualWord σ i)
    let pw := ActualWordRecoverySites.parentW (EncodedPrimalQueries.sites m i) (actualMix σ i) (actualWord σ i)
    let n := actualEmissions σ i
    let q := query σ i j a
    0<q.1.1 ∧ RealSliceFiniteQuery.Admissible (EncodedPhysicalQuerySemantics.decodedMomenta q n)
      (RealSliceFiniteQuery.queryBasis pz pw (EncodedNodeRecovery.outer pz pw n j)
        (EncodedNodeRecovery.inner pz pw n j a) (actualEnergy σ i) n) ∧ q.2=actualPrecision σ i := by
  have h := EncodedQueryRecovery.query_correct
    (ActualWordRecoverySites.parentZ (EncodedPrimalQueries.sites m i) (actualMix σ i) (actualWord σ i))
    (ActualWordRecoverySites.parentW (EncodedPrimalQueries.sites m i) (actualMix σ i) (actualWord σ i))
    (actualEmissions σ i) (ColorWordReduction.wordPrecision m) (actualEnergy σ i) (actualPrecision σ i)
    (le_refl _) j a
  exact ⟨h.1,h.2.2⟩

theorem family_length {m : Nat} (hm : 0<m) (σ : Equiv.Perm (Dart m)) (i : Nat) :
    (EncodedPrimalQueries.family (m,rotationTable σ) i).length =
      SeedRealCurrentRecovery.outerCount (actualEmissions σ i) := by
  rw [family_eq hm]
  simp

theorem compile_length {m : Nat} (σ : Equiv.Perm (Dart m)) :
    (EncodedPrimalQueries.compile (m,rotationTable σ)).length=GadgetSelection.queryCount m := by
  simp only [EncodedPrimalQueries.compile,List.length_map,List.length_range,queryCount_eq]

#print axioms family_eq
#print axioms compile_eq
#print axioms query_correct
#print axioms family_length
#print axioms compile_length
end SourceCountingReduction.PrimalQuerySemantics
