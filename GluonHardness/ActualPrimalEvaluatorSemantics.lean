import GluonHardness.ActualPrimalEvaluator
import GluonHardness.ActualPrimalRecoverySemantics
import GluonHardness.PrimalQuerySemantics
import GluonHardness.TreeInclusiveBasis

namespace SourceCountingReduction.ActualPrimalEvaluatorSemantics
open RationalInterpolationRuntime ActualPrimalEvaluator
open Color Color.FourGluonSeed Color.MedialNetwork Color.MedialChromatic
open Color.EncodedPrimalQueriesSemantics Color.EncodedMedialTableSemantics
open Color.EncodedPhysicalQuerySemantics Color.RealSliceFiniteQuery
set_option maxHeartbeats 2000000
attribute [local irreducible] ActualPrimalRecovery.recover EncodedQueryRecovery.query

/-- Accuracy at one physical basis is enough. The basis is a semantic witness,
never an input to the evaluator. All legs must be present in the serialized list. -/
def Correct (f : SharedPhysicalQuery.Query → Fraction) : Prop :=
  ∀ (q : SharedPhysicalQuery.Query) (n : Nat), q.1.2.length=4+n → 0<q.1.1 →
    (∃ E, Admissible (decodedMomenta q n) E) →
    (f q).2≠0 ∧ ∃ E, Admissible (decodedMomenta q n) E ∧
      |(value (f q) : Real)-TreeInclusiveObservable.squaredNorm (decodedMomenta q n) E 0|≤
        (1/2 : Real)^q.2*TreeInclusiveObservable.squaredNorm (decodedMomenta q n) E 0

theorem correct_any_basis (f : SharedPhysicalQuery.Query → Fraction) (hf : Correct f)
    (q : SharedPhysicalQuery.Query) (n : Nat) (hlen : q.1.2.length=4+n) (hden : 0<q.1.1)
    (E : Fin (4+n) → Fin 2 → R4) (hE : Admissible (decodedMomenta q n) E) :
    (f q).2≠0 ∧
      |(value (f q) : Real)-TreeInclusiveObservable.squaredNorm (decodedMomenta q n) E 0|≤
        (1/2 : Real)^q.2*TreeInclusiveObservable.squaredNorm (decodedMomenta q n) E 0 := by
  obtain ⟨hv,F,hF,he⟩ := hf q n hlen hden ⟨E,hE⟩
  have hn := TreeInclusiveBasis.squaredNorm_basis_independent (decodedMomenta q n) F E 0
    hE.conservation hE.null hE.nonzero (fun i => hE.channels.internal i) hF.basis hE.basis
  exact ⟨hv,by simpa only [hn] using he⟩

/-- A preferred basis chosen from the momentum data supplies the same contract.
The selector need not be passed to or evaluated by the numerical evaluator. -/
theorem correct_of_basis (f : SharedPhysicalQuery.Query → Fraction)
    (basis : ∀ _q : SharedPhysicalQuery.Query, ∀ n : Nat, Fin (4+n) → Fin 2 → R4)
    (hb : ∀ q n, q.1.2.length=4+n → 0<q.1.1 →
      (∃ E, Admissible (decodedMomenta q n) E) → Admissible (decodedMomenta q n) (basis q n))
    (hf : ∀ q n, q.1.2.length=4+n → 0<q.1.1 → Admissible (decodedMomenta q n) (basis q n) →
      (f q).2≠0 ∧ |(value (f q) : Real)-TreeInclusiveObservable.squaredNorm
        (decodedMomenta q n) (basis q n) 0|≤(1/2 : Real)^q.2*
          TreeInclusiveObservable.squaredNorm (decodedMomenta q n) (basis q n) 0) : Correct f := by
  intro q n hl hd ha
  have hB := hb q n hl hd ha
  exact ⟨(hf q n hl hd hB).1,basis q n,hB,(hf q n hl hd hB).2⟩

theorem replies_eq {m : Nat} (hm : 0<m) (σ : Equiv.Perm (Dart m))
    (f : SharedPhysicalQuery.Query → Fraction) :
    replies f (m,rotationTable σ)=List.ofFn (fun i : Fin (GadgetSelection.queryCount m) =>
      List.ofFn (fun j : Fin (SeedRealCurrentRecovery.outerCount (actualEmissions σ i.val)) =>
        List.ofFn (fun a : Fin (SeedRealCurrentRecovery.innerCount (actualEmissions σ i.val)) =>
          f (PrimalQuerySemantics.query σ i.val j a)))) := by
  rw [replies,PrimalQuerySemantics.compile_eq hm]
  simp only [List.map_ofFn,Function.comp_def]

theorem coloring_count {m : Nat} (hm : 0<m) (σ : Equiv.Perm (Dart m))
    (hfull : (RibbonEuler.vertexCycleCount σ : Int)-m+
      boundaryCycleCount σ (RibbonEuler.selected Finset.univ)=2*RibbonEuler.componentCount σ Finset.univ)
    (f : SharedPhysicalQuery.Query → Fraction) (hf : Correct f) :
    recover f ((m,rotationTable σ),vertexCount σ)=
      SubdivisionInterpolation.properColoringCount (primalGraph σ) := by
  have hq (i : Fin (GadgetSelection.queryCount m))
      (j : Fin (SeedRealCurrentRecovery.outerCount (actualEmissions σ i.val)))
      (a : Fin (SeedRealCurrentRecovery.innerCount (actualEmissions σ i.val))) :=
    PrimalQuerySemantics.query_correct σ i.val j a
  have he (i : Fin (GadgetSelection.queryCount m))
      (j : Fin (SeedRealCurrentRecovery.outerCount (actualEmissions σ i.val)))
      (a : Fin (SeedRealCurrentRecovery.innerCount (actualEmissions σ i.val))) :=
    correct_any_basis f hf (PrimalQuerySemantics.query σ i.val j a) (actualEmissions σ i.val)
      (by unfold PrimalQuerySemantics.query EncodedQueryRecovery.query; exact EncodedPhysicalQuery.compile_length _) (hq i j a).1 _ (hq i j a).2.1
  unfold recover
  rw [replies_eq hm]
  apply ActualPrimalRecoverySemantics.coloring_count hm σ hfull
  · intro i j a
    exact (he i j a).1
  · intro i j a
    have hh := (he i j a).2
    rw [(hq i j a).2.2] at hh
    exact hh

#print axioms correct_any_basis
#print axioms correct_of_basis
#print axioms replies_eq
#print axioms coloring_count
end SourceCountingReduction.ActualPrimalEvaluatorSemantics
