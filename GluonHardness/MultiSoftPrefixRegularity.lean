import GluonHardness.MultiSoftPrefixes

/-! Nonresonant hard channels on retained ratio prefixes. -/
noncomputable section
namespace Color.MultiSoftPrefixRegularity
open FourGluonSeed TreePartitions MultiSoftPrefixes MultiSoftJointUnits
open MultiSoftWeightedUnits MultiSoftJointChannels MultiSoftChannelUnits
open JointSoftRegularization Filter Topology

theorem support_subset_hard {m k : ℕ} (j : Fin m) (hj : k ≤ j.val) :
    support m k ⊆ TreeWeightedSoftBudget.hardSet j := by
  intro i hi
  have hi' : i.val < 4+k := (Finset.mem_filter.mp hi).2
  change i ∈ Finset.Iio _
  exact Finset.mem_Iio.mpr (by change i.val < 4+j.val; omega)

theorem inactive_power_zero {m k : ℕ} (A : Finset (Fin (4+m)))
    (hA : A ⊆ support m k) (hlo : 2 ≤ A.card) (hhi : A.card ≤ 2+k)
    (j : Fin m) (hj : k ≤ j.val) : channelPower A j=0 := by
  have hs := hA.trans (support_subset_hard j hj)
  rw [channelPower,Finset.inter_eq_left.mpr hs]
  simp [TreeSoftPowerBudget.denominatorWeight,show A.card ≠ 0 by omega,
    show A.card ≠ 1 by omega,show A.card ≠ 3+j.val by omega]

theorem inactive_complement_power_zero {m k : ℕ} (A : Finset (Fin (4+m)))
    (hA : A ⊆ support m k) (hlo : 2 ≤ A.card) (hhi : A.card ≤ 2+k)
    (j : Fin m) (hj : k ≤ j.val) : channelPower Aᶜ j=0 := by
  have hs := hA.trans (support_subset_hard j hj)
  have he : Aᶜ ∩ TreeWeightedSoftBudget.hardSet j=TreeWeightedSoftBudget.hardSet j \ A := by
    ext i
    simp only [Finset.mem_inter,Finset.mem_compl,Finset.mem_sdiff]
    tauto
  rw [channelPower,he,Finset.card_sdiff_of_subset hs,TreeWeightedSoftBudget.hardSet_card]
  simp [TreeSoftPowerBudget.denominatorWeight,show 4+j.val-A.card ≠ 0 by omega,
    show 4+j.val-A.card ≠ 1 by omega,show 4+j.val-A.card ≠ 3+j.val by omega]

theorem prefix_monomial_nonzero {m k : ℕ} (A : Finset (Fin (4+m)))
    (hp : ∀ j : Fin m, k ≤ j.val → channelPower A j=0)
    (v : Parameter k) (hv : v ∈ offAxes k) : channelMonomial A (embed k v) ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro j _
  by_cases hj : j.val<k
  · exact pow_ne_zero _ (by simpa only [embed,hj,dif_pos] using hv ⟨j.val,hj⟩)
  · rw [hp j (by omega),pow_zero]
    exact one_ne_zero

theorem rooted_prefix_channel_nonzero {m k : ℕ} (q : Fin m → R4)
    (hq : DirectionSeparation q) (A : Finset (Fin (4+m)))
    (hA : 2 ≤ A.card) (hAc : 2 ≤ Aᶜ.card) (hr : (0 : Fin (4+m)) ∉ A)
    (hp : ∀ j : Fin m, k ≤ j.val → channelPower A j=0) :
    ∀ᶠ v in punctured k, channel q (sumLabels A) (embed k v) ≠ 0 := by
  obtain ⟨V,hV,hV0,hfactor⟩ := rooted_joint_unit q hq A hA hAc hr
  have he : Tendsto (embed (m:=m) k) (𝓝 (0 : Parameter k)) (𝓝 0) := by
    simpa only [embed_zero] using
      ((embed_continuous (m:=m) k).continuousAt (x := (0 : Parameter k))).tendsto
  have hn : ∀ᶠ t in 𝓝 (0 : Parameter m), V t ≠ 0 := hV.eventually_ne hV0
  have hf := he.eventually (hfactor.and hn)
  have hf' : ∀ᶠ v in punctured k,
      channel q (sumLabels A) (embed k v)=channelMonomial A (embed k v)*V (embed k v) ∧
      V (embed k v) ≠ 0 := hf.filter_mono nhdsWithin_le_nhds
  filter_upwards [hf',self_mem_nhdsWithin] with v hv haxes
  rw [hv.1]
  exact mul_ne_zero (prefix_monomial_nonzero A hp v haxes) hv.2

theorem prefix_channel_nonzero {m k : ℕ} (q : Fin m → R4)
    (hq : DirectionSeparation q) (hk : k ≤ m) (A : Finset (Fin (4+m)))
    (hsub : A ⊆ support m k) (hlo : 2 ≤ A.card) (hhi : A.card ≤ 2+k) :
    ∀ᶠ v in punctured k, channel q (sumLabels A) (embed k v) ≠ 0 := by
  have hc : 2 ≤ Aᶜ.card := by
    rw [Finset.card_compl,Fintype.card_fin]
    omega
  by_cases hr : (0 : Fin (4+m)) ∉ A
  · exact rooted_prefix_channel_nonzero q hq A hlo hc hr
      (inactive_power_zero A hsub hlo hhi)
  · have hr' : (0 : Fin (4+m)) ∉ Aᶜ := by simpa using hr
    have hh := rooted_prefix_channel_nonzero q hq Aᶜ hc (by simpa using hlo) hr'
      (inactive_complement_power_zero A hsub hlo hhi)
    filter_upwards [hh] with v hv
    rwa [sumLabels_compl,channel_complement] at hv

theorem hardChannelsRegular {m k : ℕ} (q : Fin m → R4)
    (hq : DirectionSeparation q) (hk : k ≤ m) :
    ∀ᶠ v in punctured k, TreeSoftTheorem.HardChannelsRegular (momenta q k v) (support m k) := by
  have hh : ∀ A : Finset (Fin (4+m)), ∀ᶠ v in punctured k,
      A ⊆ support m k → 2 ≤ A.card → A.card ≤ (support m k).card-2 →
      channel q (sumLabels A) (embed k v) ≠ 0 := by
    intro A
    by_cases hs : A ⊆ support m k
    · by_cases hl : 2 ≤ A.card
      · by_cases hu : A.card ≤ (support m k).card-2
        · have hu' : A.card ≤ 2+k := by rw [support_card hk] at hu; omega
          exact (prefix_channel_nonzero q hq hk A hs hl hu').mono (fun _ h _ _ _ => h)
        · exact Filter.Eventually.of_forall (by intro v _ _ h; exact (hu h).elim)
      · exact Filter.Eventually.of_forall (by intro v _ h; exact (hl h).elim)
    · exact Filter.Eventually.of_forall (by intro v h; exact (hs h).elim)
  filter_upwards [Filter.eventually_all.mpr hh] with v hv
  intro A hs hl hu
  have h := hv A hs hl hu
  change dot (∑ i ∈ A, MultiSoftJointMomentum.actualMomenta q (embed k v) i)
    (∑ i ∈ A, MultiSoftJointMomentum.actualMomenta q (embed k v) i) ≠ 0
  simpa only [MultiSoftJointMomentum.subset_sum_labels,MultiSoftJointChannels.channel] using h

#print axioms hardChannelsRegular
#print axioms inactive_complement_power_zero
end Color.MultiSoftPrefixRegularity
