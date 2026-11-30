import GluonHardness.MixedWordOracleRecovery

/-! Finite analytic reduction from a genus-zero chromatic instance to admissible
relative full-amplitude queries. Source hardness and executable runtime are separate. -/
noncomputable section
set_option maxHeartbeats 2000000
namespace Color.PhysicalColoringRecovery
open MixedWordOracleRecovery SeedColorReduction SeedRealCurrentRecovery SeedPhysicalRecovery
open SeedOracleRecovery RealSliceFiniteQuery ColorWordReduction GadgetSelection
open DipoleWordBounds ThreeLayerTrace MedialNetwork MedialChromatic FiniteGraphReduction

structure WordAccess (r : ℕ) (hr : 4≤r) (mix : ℕ) (w : List (Fin r × Fin r))
    (L energy precision : ℕ) where
  parentZ : ∀ n, Fin 4 ⊕ Fin n
  parentW : ∀ n, Fin 4 ⊕ Fin n
  outer : Fin (outerCount (emissionCount r mix w)) → ℕ
  inner : Fin (outerCount (emissionCount r mix w)) → Fin (innerCount (emissionCount r mix w)) → ℕ
  outer_injective : Function.Injective outer
  outer_bound : ∀ i,outer i≤2*outerCount (emissionCount r mix w)
  inner_bound : ∀ i a,inner i a≤2*innerCount (emissionCount r mix w)
  inner_injective : ∀ i,Function.Injective (inner i)
  admissible : ∀ i a, Admissible
    (queryMomenta parentZ parentW (outer i) (inner i a) energy (emissionCount r mix w))
    (queryBasis parentZ parentW (outer i) (inner i a) energy (emissionCount r mix w))
  rational : ∀ i a, ∃ (d : ℤ) (z : Fin (4+emissionCount r mix w) → Fin 4 → ℤ),
    0<d ∧ d≤(2 : ℤ)^MultiSoftRationalEncoding.encodingHeight (emissionCount r mix w) energy
      (directionBits (emissionCount r mix w)) ∧
    (∀ b μ, |z b μ|≤(2 : ℤ)^MultiSoftRationalEncoding.encodingHeight (emissionCount r mix w)
      energy (directionBits (emissionCount r mix w))) ∧
    (∀ b,RationalRecoilBridge.realify (fun μ => (z b μ : ℚ)/(d : ℚ))=
      queryMomenta parentZ parentW (outer i) (inner i a) energy (emissionCount r mix w) b)
  recovery : ∀ answers : Fin (outerCount (emissionCount r mix w)) → Fin (innerCount (emissionCount r mix w)) → ℝ,
    (∀ i a, |answers i a-rawValue parentZ parentW (emissionCount r mix w) (outer i) (inner i a) energy|≤
      (1/2 : ℝ)^precision*rawValue parentZ parentW (emissionCount r mix w) (outer i) (inner i a) energy) →
    |recoveredWord r mix w parentZ parentW outer inner energy answers-mixedValue r hr mix w|≤(1/2 : ℝ)^L

theorem access_exists (r : ℕ) (hr : 4≤r) (mix : ℕ) (w : List (Fin r × Fin r))
    (L energy precision : ℕ)
    (hk : L+softGuard (emissionCount r mix w)≤energy)
    (hp : L+oracleGuard (emissionCount r mix w)≤precision) : Nonempty (WordAccess r hr mix w L energy precision) := by
  obtain ⟨pz,pw,j,s,hj,hjb,hsb,hs,ha,hrat,hrec⟩ :=
    MixedWordOracleRecovery.exists_recovery r hr mix w L energy precision hk hp
  exact ⟨⟨pz,pw,j,s,hj,hjb,hsb,hs,ha,hrat,hrec⟩⟩

def answerValue {r : ℕ} {hr : 4≤r} {mix : ℕ} {w : List (Fin r × Fin r)}
    {L energy precision : ℕ} (D : WordAccess r hr mix w L energy precision)
    (answers : Fin (outerCount (emissionCount r mix w)) → Fin (innerCount (emissionCount r mix w)) → ℝ) : ℝ :=
  recoveredWord r mix w D.parentZ D.parentW D.outer D.inner energy answers

def RelativeAnswers {r : ℕ} {hr : 4≤r} {mix : ℕ} {w : List (Fin r × Fin r)}
    {L energy precision : ℕ} (D : WordAccess r hr mix w L energy precision)
    (answers : Fin (outerCount (emissionCount r mix w)) → Fin (innerCount (emissionCount r mix w)) → ℝ) : Prop :=
  ∀ i a, |answers i a-rawValue D.parentZ D.parentW (emissionCount r mix w) (D.outer i) (D.inner i a) energy|≤
      (1/2 : ℝ)^precision*rawValue D.parentZ D.parentW (emissionCount r mix w) (D.outer i) (D.inner i a) energy

def emissionSize {m : ℕ} (σ : Equiv.Perm (Dart m)) (mix : Fin (queryCount m) → ℕ)
    (i : Fin (queryCount m)) : ℕ :=
  emissionCount (queryVertices m i) (mix i) (queryWord (medialWiring σ) i.val)

def coloringAccess {m : ℕ} (hm : 0<m) (σ : Equiv.Perm (Dart m))
    (mix : Fin (queryCount m) → ℕ) (i : Fin (queryCount m)) :
    WordAccess (queryVertices m i) (queryVertices_ge_four m hm i) (mix i)
      (queryWord (medialWiring σ) i.val) (wordPrecision m)
      (wordPrecision m+softGuard (emissionSize σ mix i))
      (wordPrecision m+oracleGuard (emissionSize σ mix i)) :=
  Classical.choice (access_exists _ _ _ _ _ _ _ (le_refl _) (le_refl _))

theorem coloring_identity {m : ℕ} (hm : 0<m) (σ : Equiv.Perm (Dart m))
    (hfull : (RibbonEuler.vertexCycleCount σ : ℤ)-m+
      boundaryCycleCount σ (RibbonEuler.selected Finset.univ)=2*RibbonEuler.componentCount σ Finset.univ)
    (mix : Fin (queryCount m) → ℕ)
    (hmix : ∀ i, wordPrecision m+mixingGuard (queryVertices m i)
      (queryWord (medialWiring σ) i.val).length ≤ mix i)
    (answers : ∀ i : Fin (queryCount m), Fin (outerCount (emissionSize σ mix i)) →
      Fin (innerCount (emissionSize σ mix i)) → ℝ)
    (ha : ∀ i, RelativeAnswers (coloringAccess hm σ mix i) (answers i)) :
    (8 : ℤ)^(vertexCount σ)*Int.floor ((8 : ℝ)^m*recoverHardTensor m
      (rescaleSamples m (rescaleWordSamples m (fun i => answerValue (coloringAccess hm σ mix i) (answers i))))+1/2)=
      (8 : ℤ)^m*SubdivisionInterpolation.properColoringCount (primalGraph σ) := by
  apply SeedColorReduction.recover_coloring_identity hm σ hfull mix hmix
  intro i
  exact (coloringAccess hm σ mix i).recovery (answers i) (ha i)

/-- Exact integer count after the known power-of-eight rescaling. -/
theorem coloring_count {m : ℕ} (hm : 0<m) (σ : Equiv.Perm (Dart m))
    (hfull : (RibbonEuler.vertexCycleCount σ : ℤ)-m+
      boundaryCycleCount σ (RibbonEuler.selected Finset.univ)=2*RibbonEuler.componentCount σ Finset.univ)
    (mix : Fin (queryCount m) → ℕ)
    (hmix : ∀ i, wordPrecision m+mixingGuard (queryVertices m i)
      (queryWord (medialWiring σ) i.val).length ≤ mix i)
    (answers : ∀ i : Fin (queryCount m), Fin (outerCount (emissionSize σ mix i)) →
      Fin (innerCount (emissionSize σ mix i)) → ℝ)
    (ha : ∀ i, RelativeAnswers (coloringAccess hm σ mix i) (answers i)) :
    ((8 : ℤ)^(vertexCount σ)*Int.floor ((8 : ℝ)^m*recoverHardTensor m
      (rescaleSamples m (rescaleWordSamples m (fun i => answerValue (coloringAccess hm σ mix i) (answers i))))+1/2)) /
      (8 : ℤ)^m = SubdivisionInterpolation.properColoringCount (primalGraph σ) := by
  rw [coloring_identity hm σ hfull mix hmix answers ha]
  exact Int.mul_ediv_cancel_left _ (pow_ne_zero _ (by norm_num))

#print axioms access_exists
#print axioms coloring_identity
#print axioms coloring_count
end Color.PhysicalColoringRecovery
