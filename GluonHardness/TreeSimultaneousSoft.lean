import GluonHardness.TreeChannelDiagramBridge

/-! Continuous simultaneous-soft extensions for the actual full tree amplitude. -/
noncomputable section
namespace Color.TreeSimultaneousSoft
open FourGluonSeed TreeAmplitudeModel TreePartitions TreeCurrentContinuity
open TreeSoftRegularization Filter Topology

/-- A continuous current extension induces a continuous full-amplitude extension,
with the exact original root contraction and common phase. -/
theorem amplitude_removable_of_current {n : ℕ} (p ε : ℝ → Fin n → R4)
    (c : Fin n → ColorIndex) (root : Fin n) (r : ℕ) (hε : ContinuousAt ε 0)
    (hR : Regularized (fun t => amputatedCurrent (p t) (ε t) c (Finset.univ.erase root)) r) :
    ∃ B : ℝ → ℂ, ContinuousAt B 0 ∧ ∀ᶠ (t : ℝ) in 𝓝[≠] (0 : ℝ),
      (t : ℂ)^r * amplitude (p t) (ε t) c root = B t := by
  obtain ⟨B,hB,he⟩ := hR.removable
  refine ⟨fun t => -(Complex.I^(n-3)) *
    (dot (ε t root) (B t (c root)) : ℂ),?_,?_⟩
  · exact continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp
      (continuousAt_dot _ _ 0 (continuousAt_pi.mp hε root) (continuousAt_pi.mp hB (c root))))
  · filter_upwards [he] with t ht
    rw [← ht]
    simp only [Pi.smul_apply,dot_smul_right,amplitude,Complex.ofReal_mul,Complex.ofReal_pow]
    ring

/-- The literal color-density entry has a continuous extension after twice the
soft-leaf power; no cancellation between color or polarization terms is used. -/
theorem density_removable_of_current {n : ℕ} (p ε : ℝ → Fin n → R4)
    (c d : Fin n → ColorIndex) (root : Fin n) (r : ℕ) (hε : ContinuousAt ε 0)
    (hC : Regularized (fun t => amputatedCurrent (p t) (ε t) c (Finset.univ.erase root)) r)
    (hD : Regularized (fun t => amputatedCurrent (p t) (ε t) d (Finset.univ.erase root)) r) :
    ∃ B : ℝ → ℂ, ContinuousAt B 0 ∧ ∀ᶠ (t : ℝ) in 𝓝[≠] (0 : ℝ),
      (t : ℂ)^(2*r) * amplitude (p t) (ε t) c root *
        star (amplitude (p t) (ε t) d root) = B t := by
  obtain ⟨C,hC,heC⟩ := amplitude_removable_of_current p ε c root r hε hC
  obtain ⟨D,hD,heD⟩ := amplitude_removable_of_current p ε d root r hε hD
  refine ⟨fun t => C t * star (D t),hC.mul hD.star,?_⟩
  filter_upwards [heC,heD] with t ht hu
  rw [← ht,← hu]
  simp only [star_mul',Complex.star_def,map_pow,Complex.conj_ofReal]
  rw [show 2*r=r+r by omega,pow_add]
  ring



/-- Simultaneous-soft regularity for the original full color-dressed amplitude.
All denominator orders are derived from the displayed kinematics and explicit
leading-invariant nonvanishing; no channel-factorization premise remains. -/
theorem amplitude_simultaneous_soft {n : ℕ} (p ε : ℝ → Fin n → R4)
    (q : Fin n → R4) (c : Fin n → ColorIndex) (H : Finset (Fin n)) (root : Fin n)
    (hroot : root ∈ H) (hH : 3 ≤ H.card) (hp : ContinuousAt p 0) (hε : ContinuousAt ε 0)
    (hs : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, i ∉ H → p t i = t • q i)
    (hn : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i ∈ H, dot (p t i) (p t i) = 0)
    (hc : ∀ᶠ t in 𝓝 (0 : ℝ), subsetMomentum (p t) Finset.univ = 0)
    (hg : TreeChannelClassification.GenericChannels (p 0) q H) :
    ∃ B : ℝ → ℂ, ContinuousAt B 0 ∧ ∀ᶠ (t : ℝ) in 𝓝[≠] (0 : ℝ),
      (t : ℂ)^(Hᶜ.card) * amplitude (p t) (ε t) c root = B t := by
  have hR := TreeChannelDiagramBridge.fullRoot_current_regularized p ε q c H root
    hroot hH hp hε hs hn hc hg
  have he : (Finset.univ.erase root) \ H = Hᶜ := by
    ext i
    simp only [Finset.mem_sdiff,Finset.mem_erase,Finset.mem_univ,Finset.mem_compl, and_true]
    constructor
    · exact fun h => h.2
    · intro hi
      exact ⟨fun he => hi (he ▸ hroot),hi⟩
  rw [he] at hR
  exact amplitude_removable_of_current p ε c root Hᶜ.card hε hR

/-- The corresponding genuine color-density entry has twice the soft power. -/
theorem density_simultaneous_soft {n : ℕ} (p ε : ℝ → Fin n → R4)
    (q : Fin n → R4) (c d : Fin n → ColorIndex) (H : Finset (Fin n)) (root : Fin n)
    (hroot : root ∈ H) (hH : 3 ≤ H.card) (hp : ContinuousAt p 0) (hε : ContinuousAt ε 0)
    (hs : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, i ∉ H → p t i = t • q i)
    (hn : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i ∈ H, dot (p t i) (p t i) = 0)
    (hc : ∀ᶠ t in 𝓝 (0 : ℝ), subsetMomentum (p t) Finset.univ = 0)
    (hg : TreeChannelClassification.GenericChannels (p 0) q H) :
    ∃ B : ℝ → ℂ, ContinuousAt B 0 ∧ ∀ᶠ (t : ℝ) in 𝓝[≠] (0 : ℝ),
      (t : ℂ)^(2*Hᶜ.card) * amplitude (p t) (ε t) c root *
        star (amplitude (p t) (ε t) d root) = B t := by
  obtain ⟨C,hC,heC⟩ := amplitude_simultaneous_soft p ε q c H root hroot hH hp hε hs hn hc hg
  obtain ⟨D,hD,heD⟩ := amplitude_simultaneous_soft p ε q d H root hroot hH hp hε hs hn hc hg
  refine ⟨fun t => C t * star (D t),hC.mul hD.star,?_⟩
  filter_upwards [heC,heD] with t ht hu
  rw [← ht,← hu]
  simp only [star_mul',Complex.star_def,map_pow,Complex.conj_ofReal]
  rw [show 2*Hᶜ.card=Hᶜ.card+Hᶜ.card by omega,pow_add]
  ring

#print axioms amplitude_removable_of_current
#print axioms density_removable_of_current
#print axioms amplitude_simultaneous_soft
#print axioms density_simultaneous_soft
end Color.TreeSimultaneousSoft
