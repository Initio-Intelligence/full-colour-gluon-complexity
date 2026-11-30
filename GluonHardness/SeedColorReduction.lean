import GluonHardness.FourGluonSeed
import GluonHardness.ColorWordReduction
import GluonHardness.MedialChromatic

/-! Composition of the explicit Feynman seed, finite color-word reduction,
and actual genus-zero medial/chromatic identity. Physical query access and
machine complexity are not asserted. -/
noncomputable section
namespace Color.SeedColorReduction
open DipoleWordBounds ThreeLayerTrace ColorWordReduction GadgetSelection FiniteGraphReduction
open MedialNetwork MedialChromatic LocalChannelPass
open scoped MatrixOrder ComplexOrder

def castState {r s : ℕ} (h : r=s) (ρ : StateMatrix r) : StateMatrix s := h ▸ ρ

theorem castState_density {r s : ℕ} (h : r=s) (ρ : StateMatrix r)
    (hρ : ρ.PosSemidef) (ht : Matrix.trace ρ = 1) :
    (castState h ρ).PosSemidef ∧ Matrix.trace (castState h ρ) = 1 := by
  subst s
  exact ⟨hρ,ht⟩

/-- Actual normalized four-gluon seed, grown by actual retained splittings. -/
def seedAt (r : ℕ) (hr : 4 ≤ r) : StateMatrix r :=
  castState (Nat.add_sub_of_le hr) (FourGluonSeed.grownSeed (r-4))

theorem seedAt_density (r : ℕ) (hr : 4 ≤ r) :
    (seedAt r hr).PosSemidef ∧ Matrix.trace (seedAt r hr) = 1 := by
  exact castState_density _ _ (FourGluonSeed.grownSeed_density _).1
    (FourGluonSeed.grownSeed_density _).2

theorem queryVertices_ge_four (m : ℕ) (hm : 0 < m) (i : Fin (queryCount m)) :
    4 ≤ queryVertices m i := by
  have hp : 0 < m*(i.val+1) := Nat.mul_pos hm (by omega)
  unfold queryVertices
  omega

def querySeed (m : ℕ) (hm : 0 < m) (i : Fin (queryCount m)) :
    StateMatrix (queryVertices m i) := seedAt _ (queryVertices_ge_four m hm i)

/-- Exact coloring recovery identity from approximate literal color-word
expectations on the explicitly constructed seed. The sample hypothesis remains
explicit: no scattering oracle is assumed to produce these values. -/
theorem recover_coloring_identity {m : ℕ} (hm : 0 < m) (σ : Equiv.Perm (Dart m))
    (hfull : (RibbonEuler.vertexCycleCount σ : ℤ)-m+
      boundaryCycleCount σ (RibbonEuler.selected Finset.univ) =
        2*RibbonEuler.componentCount σ Finset.univ)
    (k : Fin (queryCount m) → ℕ)
    (hk : ∀ i, wordPrecision m+mixingGuard (queryVertices m i)
      (queryWord (medialWiring σ) i.val).length ≤ k i)
    (z : Fin (queryCount m) → ℝ)
    (hz : ∀ i, |z i-(Matrix.trace (((localPass (queryVertices m i))^[k i] (querySeed m hm i))*
      wordObservable (queryWord (medialWiring σ) i.val))).re| ≤ (1/2 : ℝ)^(wordPrecision m)) :
    (8 : ℤ)^(vertexCount σ) *
      Int.floor ((8 : ℝ)^m*recoverHardTensor m (rescaleSamples m (rescaleWordSamples m z))+1/2) =
      (8 : ℤ)^m * SubdivisionInterpolation.properColoringCount (primalGraph σ) := by
  have h := recover_from_mixed_color_words (medialWiring σ) (querySeed m hm)
    (fun i => (seedAt_density _ _).1) (fun i => (seedAt_density _ _).2) k hk z hz
  rw [h]
  exact medial_integer_chromatic σ hfull

#print axioms seedAt_density
#print axioms queryVertices_ge_four
#print axioms recover_coloring_identity
end Color.SeedColorReduction
