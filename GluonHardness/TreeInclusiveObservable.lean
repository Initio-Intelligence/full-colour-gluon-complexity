import GluonHardness.TreeSimultaneousSoft

/-! Literal finite sum over every external color and two polarization labels.
The physical interpretation requires the supplied two vectors to be a complete
physical polarization basis; this file does not assume or prove that bridge. -/
noncomputable section
namespace Color.TreeInclusiveObservable
open FourGluonSeed TreeAmplitudeModel TreePartitions TreeCurrentContinuity
open Filter Topology
open scoped BigOperators

def inclusive {n : ℕ} (p : Fin n → R4) (ε : Fin n → Fin 2 → R4)
    (root : Fin n) : ℂ :=
  ∑ h : Fin n → Fin 2, ∑ c : Fin n → ColorIndex,
    amplitude p (fun i => ε i (h i)) c root *
      star (amplitude p (fun i => ε i (h i)) c root)

def squaredNorm {n : ℕ} (p : Fin n → R4) (ε : Fin n → Fin 2 → R4)
    (root : Fin n) : ℝ :=
  ∑ h : Fin n → Fin 2, ∑ c : Fin n → ColorIndex,
    Complex.normSq (amplitude p (fun i => ε i (h i)) c root)

theorem squaredNorm_nonneg {n : ℕ} (p : Fin n → R4) (ε : Fin n → Fin 2 → R4)
    (root : Fin n) : 0 ≤ squaredNorm p ε root := by
  apply Finset.sum_nonneg
  intro h _
  apply Finset.sum_nonneg
  intro c _
  exact Complex.normSq_nonneg _

theorem squaredNorm_eq_inclusive {n : ℕ} (p : Fin n → R4)
    (ε : Fin n → Fin 2 → R4) (root : Fin n) :
    (squaredNorm p ε root : ℂ) = inclusive p ε root := by
  simp only [squaredNorm, inclusive, Complex.ofReal_sum, Complex.star_def,
    Complex.mul_conj]

theorem inclusive_simultaneous_soft {n : ℕ} (p : ℝ → Fin n → R4)
    (ε : ℝ → Fin n → Fin 2 → R4) (q : Fin n → R4)
    (H : Finset (Fin n)) (root : Fin n)
    (hroot : root ∈ H) (hH : 3 ≤ H.card) (hp : ContinuousAt p 0)
    (hε : ContinuousAt ε 0)
    (hs : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, i ∉ H → p t i = t • q i)
    (hn : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i ∈ H, dot (p t i) (p t i) = 0)
    (hc : ∀ᶠ t in 𝓝 (0 : ℝ), subsetMomentum (p t) Finset.univ = 0)
    (hg : TreeChannelClassification.GenericChannels (p 0) q H) :
    ∃ B : ℝ → ℂ, ContinuousAt B 0 ∧ ∀ᶠ (t : ℝ) in 𝓝[≠] (0 : ℝ),
      (t : ℂ)^(2*Hᶜ.card) * inclusive (p t) (ε t) root = B t := by
  have he (h : Fin n → Fin 2) : ContinuousAt (fun t i => ε t i (h i)) 0 :=
    continuousAt_pi.mpr fun i => continuousAt_pi.mp (continuousAt_pi.mp hε i) (h i)
  have hex (h : Fin n → Fin 2) (c : Fin n → ColorIndex) :=
    TreeSimultaneousSoft.density_simultaneous_soft p (fun t i => ε t i (h i)) q c c
      H root hroot hH hp (he h) hs hn hc hg
  choose B hB hEq using hex
  refine ⟨fun t => ∑ h, ∑ c, B h c t, ?_, ?_⟩
  · apply continuousAt_sum
    intro h _
    apply continuousAt_sum
    intro c _
    exact hB h c
  · have hall : ∀ᶠ (t : ℝ) in 𝓝[≠] (0 : ℝ), ∀ h c,
        (t : ℂ)^(2*Hᶜ.card) * amplitude (p t) (fun i => ε t i (h i)) c root *
          star (amplitude (p t) (fun i => ε t i (h i)) c root) = B h c t := by
      exact Filter.eventually_all.mpr fun h => Filter.eventually_all.mpr fun c => hEq h c
    filter_upwards [hall] with t ht
    simp only [inclusive, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro h _
    apply Finset.sum_congr rfl
    intro c _
    simpa only [mul_assoc] using ht h c

theorem squaredNorm_simultaneous_soft {n : ℕ} (p : ℝ → Fin n → R4)
    (ε : ℝ → Fin n → Fin 2 → R4) (q : Fin n → R4)
    (H : Finset (Fin n)) (root : Fin n)
    (hroot : root ∈ H) (hH : 3 ≤ H.card) (hp : ContinuousAt p 0)
    (hε : ContinuousAt ε 0)
    (hs : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, i ∉ H → p t i = t • q i)
    (hn : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i ∈ H, dot (p t i) (p t i) = 0)
    (hc : ∀ᶠ t in 𝓝 (0 : ℝ), subsetMomentum (p t) Finset.univ = 0)
    (hg : TreeChannelClassification.GenericChannels (p 0) q H) :
    ∃ B : ℝ → ℝ, ContinuousAt B 0 ∧ ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      t^(2*Hᶜ.card) * squaredNorm (p t) (ε t) root = B t := by
  obtain ⟨B,hB,hEq⟩ := inclusive_simultaneous_soft p ε q H root
    hroot hH hp hε hs hn hc hg
  refine ⟨fun t => (B t).re,Complex.continuous_re.continuousAt.comp hB,?_⟩
  filter_upwards [hEq] with t ht
  rw [← squaredNorm_eq_inclusive] at ht
  have he := congrArg Complex.re ht
  simpa only [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re] using he

#print axioms inclusive_simultaneous_soft
#print axioms squaredNorm_nonneg
#print axioms squaredNorm_eq_inclusive
#print axioms squaredNorm_simultaneous_soft
end Color.TreeInclusiveObservable
