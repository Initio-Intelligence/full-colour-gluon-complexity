import GluonHardness.TreeChannelFactors
import GluonHardness.TreeSoftPowerBudget

/-! Construct actual channel factors from explicit finite hard/soft genericity. -/
noncomputable section
namespace Color.TreeChannelClassification
open FourGluonSeed TreeAmplitudeModel TreePartitions TreeCurrentContinuity
open TreeChannelFactors TreeSoftPowerBudget Filter Topology

/-- Explicit invariant conditions on soft sums, one-hard couplings, and mixed
hard channels. These contain no assumed factorization or pole-degree theorem. -/
structure GenericChannels {n : ℕ} (p₀ q : Fin n → R4) (H : Finset (Fin n)) : Prop where
  pure : ∀ B : Finset (Fin n), B ⊆ Hᶜ → 2 ≤ B.card →
    dot (subsetMomentum q B) (subsetMomentum q B) ≠ 0
  one : ∀ i ∈ H, ∀ B : Finset (Fin n), B ⊆ Hᶜ → B.Nonempty →
    dot (p₀ i) (subsetMomentum q B) ≠ 0
  mixed : ∀ B ⊆ H, 2 ≤ B.card → B.card ≤ H.card-2 →
    dot (subsetMomentum p₀ B) (subsetMomentum p₀ B) ≠ 0

theorem denominatorWeight_natCast (h k : ℕ) :
    ((denominatorWeight h k).toNat : ℤ) = denominatorWeight h k := by
  unfold denominatorWeight
  split_ifs <;> norm_num

theorem sdiff_soft {n : ℕ} (A H : Finset (Fin n)) : A \ H ⊆ Hᶜ := by
  intro i hi
  simpa using (Finset.mem_sdiff.mp hi).2

theorem one_hard_soft_nonempty {n : ℕ} (A H : Finset (Fin n)) (hA : 2 ≤ A.card)
    (hAH : (A ∩ H).card = 1) : (A \ H).Nonempty := by
  apply Finset.card_pos.mp
  have hc := Finset.card_sdiff_add_card_inter A H
  omega

theorem hardCount_le_excluding_root {n : ℕ} (A H : Finset (Fin n)) (root : Fin n)
    (hroot : root ∈ H) (hA : A ⊆ Finset.univ.erase root) : (A ∩ H).card ≤ H.card-1 := by
  have hsub : A ∩ H ⊆ H.erase root := by
    intro i hi
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (hA (Finset.mem_inter.mp hi).1)).1,
      (Finset.mem_inter.mp hi).2⟩
  have hc := Finset.card_le_card hsub
  rwa [Finset.card_erase_of_mem hroot] at hc

theorem complement_hard_singleton {n : ℕ} (A H : Finset (Fin n)) (root : Fin n)
    (hroot : root ∈ H) (hA : A ⊆ Finset.univ.erase root)
    (hAH : (A ∩ H).card = H.card-1) : (Finset.univ \ A) ∩ H = {root} := by
  have hrA : root ∉ A := fun hr => Finset.notMem_erase root Finset.univ (hA hr)
  have hpos := Finset.card_pos.mpr ⟨root,hroot⟩
  have hc := Finset.card_sdiff_add_card_inter H A
  rw [Finset.inter_comm H A,hAH] at hc
  have hd : (H \ A).card = 1 := by omega
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp hd
  have hri : root = i := by
    have hm : root ∈ H \ A := Finset.mem_sdiff.mpr ⟨hroot,hrA⟩
    rw [hi] at hm
    exact Finset.mem_singleton.mp hm
  subst i
  have he : (Finset.univ \ A) ∩ H = H \ A := by ext i; simp; tauto
  exact he.trans hi

def oneHardChannel {n : ℕ} (p : ℝ → Fin n → R4) (q : Fin n → R4)
    (H A : Finset (Fin n)) (hp : ContinuousAt p 0)
    (hs : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, i ∉ H → p t i = t • q i)
    (hn : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i ∈ H, dot (p t i) (p t i) = 0)
    (hg : GenericChannels (p 0) q H) (hA : 2 ≤ A.card) (hAH : (A ∩ H).card = 1) :
    Factor (fun t => dot (subsetMomentum (p t) A) (subsetMomentum (p t) A)) 1 := by
  let i := Classical.choose (Finset.card_eq_one.mp hAH)
  have hi : A ∩ H = {i} := Classical.choose_spec (Finset.card_eq_one.mp hAH)
  have hiH : i ∈ H := by
    have hm : i ∈ A ∩ H := by rw [hi]; simp
    exact (Finset.mem_inter.mp hm).2
  exact channel_one_hard p q A H i hi (continuousAt_pi.mp hp i)
    (hs.mono fun t ht k hk => ht k (Finset.mem_sdiff.mp hk).2)
    (hn.mono fun t ht => ht i hiH)
    (hg.one i hiH (A \ H) (sdiff_soft A H) (one_hard_soft_nonempty A H hA hAH))

/-- Every actual internal channel receives precisely the degree used by the
checked combinatorial budget, from explicit genericity and kinematic equations. -/
def channelFactor {n : ℕ} (p : ℝ → Fin n → R4) (q : Fin n → R4)
    (H : Finset (Fin n)) (root : Fin n) (hroot : root ∈ H) (hH : 3 ≤ H.card)
    (hp : ContinuousAt p 0)
    (hs : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, i ∉ H → p t i = t • q i)
    (hn : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i ∈ H, dot (p t i) (p t i) = 0)
    (hc : ∀ᶠ t in 𝓝 (0 : ℝ), subsetMomentum (p t) Finset.univ = 0)
    (hg : GenericChannels (p 0) q H)
    (A : Finset (Fin n)) (hA : A ⊆ Finset.univ.erase root)
    (hcard : 2 ≤ A.card) (hcompl : 2 ≤ (Finset.univ \ A).card) :
    Factor (fun t => dot (subsetMomentum (p t) A) (subsetMomentum (p t) A))
      (denominatorWeight (H.card-1) (A ∩ H).card).toNat := by
  have hbound := hardCount_le_excluding_root A H root hroot hA
  by_cases hzero : (A ∩ H).card = 0
  · have he : A ∩ H = ∅ := Finset.card_eq_zero.mp hzero
    have hsoftcard : 2 ≤ (A \ H).card := by
      have h := Finset.card_sdiff_add_card_inter A H
      omega
    simpa [denominatorWeight,hzero] using channel_pure_soft p q A H he
      (hs.mono fun t ht k hk => ht k (Finset.mem_sdiff.mp hk).2)
      (hg.pure (A \ H) (sdiff_soft A H) hsoftcard)
  · by_cases hone : (A ∩ H).card = 1
    · simpa [denominatorWeight,hzero,hone] using oneHardChannel p q H A hp hs hn hg hcard hone
    · by_cases hall : (A ∩ H).card = H.card-1
      · have hcomp := complement_hard_singleton A H root hroot hA hall
        have hcompcard : ((Finset.univ \ A) ∩ H).card = 1 := by rw [hcomp]; simp
        have hf := Factor.complement p A Finset.univ (Finset.subset_univ _) hc
          (oneHardChannel p q H (Finset.univ \ A) hp hs hn hg hcompl hcompcard)
        simpa [denominatorWeight,hzero,hone,hall,show H.card-1 ≠ 0 by omega] using hf
      · have hmid : 2 ≤ (A ∩ H).card ∧ (A ∩ H).card ≤ H.card-2 := by omega
        have hbaseline : subsetMomentum (p 0) A = subsetMomentum (p 0) (A ∩ H) := by
          rw [channel_split (p 0) q A H 0
            (fun i hi => hs.self_of_nhds i (Finset.mem_sdiff.mp hi).2)]
          simp
        have hf := regular_factor (fun t => subsetMomentum (p t) A)
          (continuousAt_subsetMomentum p 0 hp A)
          (by rw [hbaseline]; exact hg.mixed (A ∩ H) Finset.inter_subset_right hmid.1 hmid.2)
        simpa [denominatorWeight,hzero,hone,hall,show H.card-1 ≠ 0 by omega] using hf

/-- All classified channels are genuinely nonzero near zero away from t=0. -/
theorem factor_eventually_nonzero {D : ℝ → ℝ} {d : ℕ} (f : Factor D d) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), D t ≠ 0 := by
  filter_upwards [f.equation.filter_mono nhdsWithin_le_nhds,
    (f.continuous.eventually_ne f.nonzero).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with t ht hu htn
  rw [ht]
  exact mul_ne_zero (pow_ne_zero d htn) hu

#print axioms complement_hard_singleton
#print axioms oneHardChannel
#print axioms channelFactor
#print axioms factor_eventually_nonzero
end Color.TreeChannelClassification
