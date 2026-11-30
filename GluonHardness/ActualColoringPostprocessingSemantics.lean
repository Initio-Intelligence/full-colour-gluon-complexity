import GluonHardness.ActualColoringPostprocessing
import GluonHardness.ActualHistogramRecoverySemantics
import GluonHardness.EncodedColoringRoundingSemantics

namespace SourceCountingReduction.ActualColoringPostprocessingSemantics
open ActualColoringPostprocessing RationalInterpolationRuntime
open Color Color.GadgetSelection Color.ColorWordReduction Color.FiniteGraphReduction
open Color.SeedColorReduction Color.MedialNetwork Color.MedialChromatic
open Color.DipoleWordBounds Color.LocalChannelPass Color.ThreeLayerTrace
set_option maxHeartbeats 1000000

theorem scaleSample_real (m : Nat) (ys : Fin (queryCount m) → Fraction) (i : Fin (queryCount m)) :
    (value (scaleSample m i.val (ys i)) : Real)=
      (rescaleSamples m (rescaleWordSamples m (fun j => (value (ys j) : Real)))) i := by
  rw [scaleSample_value]
  push_cast
  simp only [rescaleSamples,rescaleWordSamples,inverseTraceScale,
    ActualColoringPostprocessing.queryVertices,Color.ColorWordReduction.queryVertices]
  ring

theorem tensorValue_real (m : Nat) (ys : Fin (queryCount m) → Fraction)
    (hy : ∀ i,(ys i).2≠0) :
    (value (tensorValue m (List.ofFn ys)) : Real)=
      recoverHardTensor m (rescaleSamples m (rescaleWordSamples m (fun i => (value (ys i) : Real)))) := by
  rw [tensorValue,scaledSamples_ofFn]
  have h := ActualHistogramRecoverySemantics.recover_hardTensor m
    (fun i => scaleSample m i.val (ys i)) (fun i => scaleSample_valid _ _ _ (hy i))
  have he : (fun i => (value (scaleSample m i.val (ys i)) : Real))=
      rescaleSamples m (rescaleWordSamples m (fun i => (value (ys i) : Real))) :=
    funext (scaleSample_real m ys)
  rw [he] at h
  exact h

theorem recover_formula (m v : Nat) (ys : Fin (queryCount m) → Fraction)
    (hy : ∀ i,(ys i).2≠0) :
    recover m v (List.ofFn ys)=
      ((8 : Int)^v*Int.floor ((8 : Real)^m*recoverHardTensor m
        (rescaleSamples m (rescaleWordSamples m (fun i => (value (ys i) : Real))))+1/2))/(8 : Int)^m := by
  have hv := tensorValue_valid m (List.ofFn ys)
    (by intro y hy'; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hy'; exact hy i)
  rw [recover,EncodedColoringRoundingSemantics.finalCount_real m v _ hv]
  have he := tensorValue_real m ys hy
  simp only [value,Rat.cast_div,Rat.cast_intCast] at he
  rw [he]
  simp only [value,Rat.cast_div,Rat.cast_intCast]

/-- Complete exact arithmetic postprocessing from valid rational word replies
with the proved word-error budget. Physical production of those replies remains
an explicit preceding layer. -/
theorem coloring_count {m : Nat} (hm : 0<m) (σ : Equiv.Perm (Dart m))
    (hfull : (RibbonEuler.vertexCycleCount σ : Int)-m+
      boundaryCycleCount σ (RibbonEuler.selected Finset.univ)=2*RibbonEuler.componentCount σ Finset.univ)
    (mix : Fin (queryCount m) → Nat)
    (hmix : ∀ i, wordPrecision m+mixingGuard (ColorWordReduction.queryVertices m i)
      (queryWord (medialWiring σ) i.val).length≤mix i)
    (ys : Fin (queryCount m) → Fraction) (hy : ∀ i,(ys i).2≠0)
    (herr : ∀ i, |(value (ys i) : Real)-
      (Matrix.trace (((localPass (ColorWordReduction.queryVertices m i))^[mix i] (querySeed m hm i))*
        wordObservable (queryWord (medialWiring σ) i.val))).re|≤(1/2 : Real)^(wordPrecision m)) :
    recover m (vertexCount σ) (List.ofFn ys)=SubdivisionInterpolation.properColoringCount (primalGraph σ) := by
  rw [recover_formula m _ ys hy,SeedColorReduction.recover_coloring_identity hm σ hfull mix hmix _ herr]
  exact Int.mul_ediv_cancel_left _ (pow_ne_zero _ (by norm_num))

#print axioms scaleSample_real
#print axioms tensorValue_real
#print axioms recover_formula
#print axioms coloring_count
end SourceCountingReduction.ActualColoringPostprocessingSemantics
