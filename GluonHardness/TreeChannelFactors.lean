import GluonHardness.TreeCurrentContinuity
import GluonHardness.TreeSoftRecoil

/-! Actual simultaneous-soft channel factors.  The unit hypotheses below are
explicit invariant nonvanishing conditions, not assumed propagator orders. -/
noncomputable section
namespace Color.TreeChannelFactors
open FourGluonSeed TreeAmplitudeModel TreePartitions TreeCurrentContinuity
open TreeSoftRecoil Filter Topology

/-- A local factorization of an actual denominator, with a continuous nonzero unit. -/
structure Factor (D : ℝ → ℝ) (d : ℕ) where
  unit : ℝ → ℝ
  continuous : ContinuousAt unit 0
  nonzero : unit 0 ≠ 0
  equation : ∀ᶠ t in 𝓝 (0 : ℝ), D t = t^d * unit t

theorem Factor.inverse_limit {D : ℝ → ℝ} {d : ℕ} (h : Factor D d) :
    Tendsto (fun t : ℝ => t^d * (D t)⁻¹) (𝓝[≠] 0) (𝓝 ((h.unit 0)⁻¹)) := by
  have hl : Tendsto (fun t => (h.unit t)⁻¹) (𝓝[≠] (0 : ℝ)) (𝓝 ((h.unit 0)⁻¹)) :=
    (h.continuous.inv₀ h.nonzero).tendsto.mono_left nhdsWithin_le_nhds
  apply Tendsto.congr' _ hl
  filter_upwards [h.equation.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with t ht htn
  have hn : t ≠ 0 := htn
  rw [ht,mul_inv_rev]
  have hn' := pow_ne_zero d hn
  field_simp

/-- The actual sum of channel momenta splits into its hard and soft labels. -/
theorem channel_split {n : ℕ} (p q : Fin n → R4) (A H : Finset (Fin n)) (t : ℝ)
    (hs : ∀ i ∈ A \ H, p i = t • q i) :
    subsetMomentum p A = subsetMomentum p (A ∩ H) + t • subsetMomentum q (A \ H) := by
  classical
  have hu : (A ∩ H) ∪ (A \ H) = A := by ext i; simp; tauto
  have hd : Disjoint (A ∩ H) (A \ H) := by
    rw [Finset.disjoint_left]
    intro i hi hj
    simp only [Finset.mem_inter,Finset.mem_sdiff] at hi hj
    exact hj.2 hi.2
  unfold subsetMomentum
  have hh := Finset.sum_union hd (f := p)
  rw [hu] at hh
  rw [hh]
  congr 1
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  exact hs

def oneHardUnit (p : ℝ → R4) (Q : R4) (t : ℝ) : ℝ :=
  2*dot (p t) Q+t*dot Q Q

theorem one_hard_equation (p Q : R4) (t : ℝ) (hp : dot p p = 0) :
    dot (p+t • Q) (p+t • Q) = t*(2*dot p Q+t*dot Q Q) := by
  simp only [dot_add_left,dot_add_right,dot_smul_left,dot_smul_right,hp,dot_comm Q p]
  ring

def one_hard_factor (p : ℝ → R4) (Q : R4) (hp : ContinuousAt p 0)
    (hn : ∀ᶠ t in 𝓝 (0 : ℝ), dot (p t) (p t) = 0)
    (hQ : dot (p 0) Q ≠ 0) :
    Factor (fun t => dot (p t+t • Q) (p t+t • Q)) 1 := by
  refine ⟨oneHardUnit p Q, ?_, ?_, ?_⟩
  · exact (continuousAt_const.mul (continuousAt_dot p (fun _ => Q) 0 hp continuousAt_const)).add
      (continuousAt_id.mul continuousAt_const)
  · simpa [oneHardUnit] using mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hQ
  · filter_upwards [hn] with t ht
    simpa only [oneHardUnit,pow_one] using one_hard_equation (p t) Q t ht

def pure_soft_factor (Q : R4) (hQ : dot Q Q ≠ 0) :
    Factor (fun t : ℝ => dot (t • Q) (t • Q)) 2 := by
  refine ⟨fun _ => dot Q Q, continuousAt_const, hQ, ?_⟩
  exact Eventually.of_forall (fun t => by
    simp only [dot_smul_left,dot_smul_right,pow_two]; ring)

def regular_factor (P : ℝ → R4) (hP : ContinuousAt P 0)
    (hn : dot (P 0) (P 0) ≠ 0) : Factor (fun t => dot (P t) (P t)) 0 := by
  exact ⟨fun t => dot (P t) (P t),continuousAt_dot P P 0 hP hP,hn,
    Eventually.of_forall (fun _ => by simp)⟩

/-- Momentum conservation identifies complementary propagators exactly. -/
theorem channel_complement {n : ℕ} (p : Fin n → R4) (A S : Finset (Fin n))
    (hA : A ⊆ S) (hc : subsetMomentum p S = 0) :
    dot (subsetMomentum p A) (subsetMomentum p A) =
      dot (subsetMomentum p (S \ A)) (subsetMomentum p (S \ A)) := by
  have hm : subsetMomentum p (S \ A) = -subsetMomentum p A := by
    have hh := Finset.sum_sdiff hA (f := p)
    change (∑ i ∈ S \ A, p i) = -(∑ i ∈ A, p i)
    have hh' : (∑ i ∈ S \ A, p i) + (∑ i ∈ A, p i) = 0 := by
      simpa [subsetMomentum] using hh.trans hc
    exact eq_neg_of_add_eq_zero_left hh'
  rw [hm]
  simp only [dot,Pi.neg_apply]
  ring

/-- No hard labels: the genuine channel has a quadratic soft factor. -/
def channel_pure_soft {n : ℕ} (p : ℝ → Fin n → R4) (q : Fin n → R4)
    (A H : Finset (Fin n)) (hAH : A ∩ H = ∅)
    (hs : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i ∈ A \ H, p t i = t • q i)
    (hQ : dot (subsetMomentum q (A \ H)) (subsetMomentum q (A \ H)) ≠ 0) :
    Factor (fun t => dot (subsetMomentum (p t) A) (subsetMomentum (p t) A)) 2 := by
  let h := pure_soft_factor (subsetMomentum q (A \ H)) hQ
  refine ⟨h.unit,h.continuous,h.nonzero,?_⟩
  filter_upwards [hs,h.equation] with t ht he
  rw [channel_split (p t) q A H t ht,hAH]
  simpa [subsetMomentum] using he

/-- One hard label: its exact nullness removes the constant term, leaving order one. -/
def channel_one_hard {n : ℕ} (p : ℝ → Fin n → R4) (q : Fin n → R4)
    (A H : Finset (Fin n)) (i : Fin n) (hAH : A ∩ H = {i})
    (hp : ContinuousAt (fun t => p t i) 0)
    (hs : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ j ∈ A \ H, p t j = t • q j)
    (hn : ∀ᶠ t in 𝓝 (0 : ℝ), dot (p t i) (p t i) = 0)
    (hQ : dot (p 0 i) (subsetMomentum q (A \ H)) ≠ 0) :
    Factor (fun t => dot (subsetMomentum (p t) A) (subsetMomentum (p t) A)) 1 := by
  let h := one_hard_factor (fun t => p t i) (subsetMomentum q (A \ H)) hp hn hQ
  refine ⟨h.unit,h.continuous,h.nonzero,?_⟩
  filter_upwards [hs,h.equation] with t ht he
  rw [channel_split (p t) q A H t ht,hAH]
  simpa [subsetMomentum] using he

/-- The one-hard complementary channel gives the second boundary pole class. -/
def Factor.complement {n : ℕ} (p : ℝ → Fin n → R4) (A S : Finset (Fin n))
    (hA : A ⊆ S) (hc : ∀ᶠ t in 𝓝 (0 : ℝ), subsetMomentum (p t) S = 0)
    {d : ℕ} (h : Factor (fun t => dot (subsetMomentum (p t) (S \ A))
      (subsetMomentum (p t) (S \ A))) d) :
    Factor (fun t => dot (subsetMomentum (p t) A) (subsetMomentum (p t) A)) d := by
  refine ⟨h.unit,h.continuous,h.nonzero,?_⟩
  filter_upwards [hc,h.equation] with t ht he
  rw [channel_complement (p t) A S hA ht]
  exact he

#print axioms Factor.inverse_limit
#print axioms channel_pure_soft
#print axioms channel_one_hard
#print axioms Factor.complement
end Color.TreeChannelFactors
