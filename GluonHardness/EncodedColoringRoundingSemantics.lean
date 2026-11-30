import GluonHardness.EncodedColoringRounding
import GluonHardness.PhysicalColoringRecovery

namespace Color.EncodedColoringRoundingSemantics
open EncodedColoringRounding
open PhysicalColoringRecovery MixedWordOracleRecovery SeedColorReduction
open SeedRealCurrentRecovery SeedPhysicalRecovery SeedOracleRecovery RealSliceFiniteQuery
open ColorWordReduction GadgetSelection DipoleWordBounds ThreeLayerTrace
open MedialNetwork MedialChromatic FiniteGraphReduction

theorem rounded_real (m : Nat) (y : Int × Int) (hy : y.2≠0) :
    rounded m y=Int.floor ((8 : Real)^m*((y.1 : Real)/y.2)+1/2) := by
  rw [rounded_correct m y hy]
  symm
  simpa using (Rat.floor_cast (α := Real) ((8 : Rat)^m*((y.1 : Rat)/y.2)+1/2))

theorem finalCount_real (m v : Nat) (y : Int × Int) (hy : y.2≠0) :
    finalCount m v y=((8 : Int)^v*Int.floor ((8 : Real)^m*((y.1 : Real)/y.2)+1/2))/(8 : Int)^m := by
  simp only [finalCount,powerEight_eq,rounded_real m y hy]

/-- The compiled final division applies to the exact integer identity supplied by
    chromatic recovery, without a sign or divisibility promise on the input fraction. -/
theorem count_of_identity (m v : Nat) (y : Int × Int) (hy : y.2≠0) (N : Int)
    (h : (8 : Int)^v*Int.floor ((8 : Real)^m*((y.1 : Real)/y.2)+1/2)=(8 : Int)^m*N) :
    finalCount m v y=N := by
  rw [finalCount_real m v y hy,h]
  exact Int.mul_ediv_cancel_left _ (pow_ne_zero _ (by norm_num))

theorem coloring_count {m : Nat} (hm : 0<m) (σ : Equiv.Perm (Dart m))
    (hfull : (RibbonEuler.vertexCycleCount σ : Int)-m+
      boundaryCycleCount σ (RibbonEuler.selected Finset.univ)=2*RibbonEuler.componentCount σ Finset.univ)
    (mix : Fin (queryCount m) → Nat)
    (hmix : ∀ i, wordPrecision m+mixingGuard (queryVertices m i)
      (queryWord (medialWiring σ) i.val).length ≤ mix i)
    (answers : ∀ i : Fin (queryCount m), Fin (outerCount (emissionSize σ mix i)) →
      Fin (innerCount (emissionSize σ mix i)) → Real)
    (ha : ∀ i, RelativeAnswers (coloringAccess hm σ mix i) (answers i))
    (y : Int × Int) (hy : y.2≠0)
    (he : (y.1 : Real)/y.2=recoverHardTensor m
      (rescaleSamples m (rescaleWordSamples m
        (fun i => answerValue (coloringAccess hm σ mix i) (answers i))))) :
    finalCount m (vertexCount σ) y=
      SubdivisionInterpolation.properColoringCount (primalGraph σ) := by
  rw [finalCount_real m _ y hy,he]
  exact PhysicalColoringRecovery.coloring_count hm σ hfull mix hmix answers ha

#print axioms rounded_real
#print axioms finalCount_real
#print axioms count_of_identity
#print axioms coloring_count
end Color.EncodedColoringRoundingSemantics
