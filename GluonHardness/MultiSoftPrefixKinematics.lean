import GluonHardness.MultiSoftPrefixes

/-! Actual on-shell kinematics on successive last-ratio soft slices. -/
noncomputable section
namespace Color.MultiSoftPrefixKinematics
open FourGluonSeed TreeAmplitudeModel TreePartitions TreeSoftTheorem
open MultiSoftRecoil MultiSoftJointChannels MultiSoftPrefixes JointSoftRegularization Filter Topology

variable {m k : ℕ}

theorem outside_momentum (q : Fin m → R4) (v : Fin k → ℝ) (i : Fin (4+m))
    (hi : i ∉ MultiSoftPrefixes.support m k) : MultiSoftPrefixes.momenta q k v i=0 := by
  obtain ⟨z,rfl⟩ := finSumFinEquiv.surjective i
  cases z with
  | inl a =>
    have ha : finSumFinEquiv (Sum.inl a) ∈ MultiSoftPrefixes.support m k := by
      simp only [MultiSoftPrefixes.support,Finset.mem_filter,Finset.mem_univ,true_and]
      change a.val<4+k
      omega
    exact (hi ha).elim
  | inr a =>
    have ha : k ≤ a.val := by
      simp only [MultiSoftPrefixes.support,Finset.mem_filter,Finset.mem_univ,true_and] at hi
      change ¬4+a.val<4+k at hi
      omega
    exact inactive_momentum q v a ha

theorem conservation_on_support (q : Fin m → R4) (v : Fin k → ℝ) :
    subsetMomentum (MultiSoftPrefixes.momenta q k v) (MultiSoftPrefixes.support m k)=0 := by
  have he : (∑ i ∈ MultiSoftPrefixes.support m k, MultiSoftPrefixes.momenta q k v i)=
      ∑ i, MultiSoftPrefixes.momenta q k v i :=
    Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => outside_momentum q v i hi)
  exact he.trans (prefix_conservation q v)

theorem hard_conservation (q : Fin m → R4) (hk : k<m) (v : Fin k → ℝ) (u : ℝ) :
    subsetMomentum (MultiSoftPrefixes.momenta q (k+1) (Fin.snoc v u)) (MultiSoftPrefixes.support m k)=
      -(u • ((∏ j, v j) • q ⟨k,hk⟩)) := by
  have hh := conservation_on_support q (Fin.snoc v u)
  rw [support_succ hk] at hh
  unfold subsetMomentum at hh ⊢
  rw [Finset.sum_insert (newest_not_mem hk),newest_momentum q hk v u] at hh
  have he := eq_neg_of_add_eq_zero_right hh
  rw [he,smul_smul,mul_comm u]

theorem joint_momenta_continuousAt (q : Fin m → R4) (x : Parameter m)
    (hn : dot (totalOutgoing q (ratioEnergy x)) ell ≠ 0) :
    ContinuousAt (TreeJointChannelBridge.actualMomenta q) x := by
  have hQ := (outgoing_continuous q).continuousAt (x := x)
  have hFirst : ContinuousAt (fun t : Parameter m => incomingFirst (totalOutgoing q (ratioEnergy t))) x :=
    ((continuousAt_dot _ _ x hQ hQ).div
      (continuousAt_const.mul (continuousAt_dot _ _ x hQ continuousAt_const))
      (mul_ne_zero (by norm_num) hn)).smul continuousAt_const
  apply continuousAt_pi.mpr
  intro i
  cases hi : finSumFinEquiv.symm i with
  | inl a =>
    change ContinuousAt (fun t => MultiSoftRecoil.momenta q (ratioEnergy t) (finSumFinEquiv.symm i)) x
    rw [hi]
    simp only [MultiSoftRecoil.momenta]
    split_ifs
    · exact hFirst.neg
    · exact (hQ.sub hFirst).neg
    · exact continuousAt_const
  | inr a =>
    change ContinuousAt (fun t => MultiSoftRecoil.momenta q (ratioEnergy t) (finSumFinEquiv.symm i)) x
    rw [hi]
    exact (ratioEnergy_continuous a).continuousAt.smul continuousAt_const

theorem joint_polarizations_continuousAt (q : Fin m → R4) (E : Fin m → Fin 2 → R4)
    (x : Parameter m) (hn : dot (totalOutgoing q (ratioEnergy x)) ell ≠ 0) :
    ContinuousAt (fun t : Parameter m => fullPolarizations q E (ratioEnergy t)) x := by
  have hQ := (outgoing_continuous q).continuousAt (x := x)
  have hFirst : ContinuousAt (fun t : Parameter m => incomingFirst (totalOutgoing q (ratioEnergy t))) x :=
    ((continuousAt_dot _ _ x hQ hQ).div
      (continuousAt_const.mul (continuousAt_dot _ _ x hQ continuousAt_const))
      (mul_ne_zero (by norm_num) hn)).smul continuousAt_const
  have hSecond := hQ.sub hFirst
  apply continuousAt_pi.mpr
  intro i
  apply continuousAt_pi.mpr
  intro a
  cases hi : finSumFinEquiv.symm i with
  | inl b =>
    change ContinuousAt (fun t => MultiSoftRecoil.polarizations q E (ratioEnergy t) (finSumFinEquiv.symm i) a) x
    rw [hi]
    simp only [MultiSoftRecoil.polarizations]
    split_ifs
    · exact continuousAt_const.sub (((continuousAt_dot _ _ x hSecond continuousAt_const).div
        (continuousAt_dot _ _ x hSecond continuousAt_const)
        (by change dot (incomingSecond (totalOutgoing q (ratioEnergy x))) ell ≠ 0
            rwa [incomingSecond_reference])).smul continuousAt_const)
    · exact continuousAt_const
  | inr b =>
    change ContinuousAt (fun t => MultiSoftRecoil.polarizations q E (ratioEnergy t) (finSumFinEquiv.symm i) a) x
    rw [hi]
    exact continuousAt_const

def sliceMomenta (q : Fin m → R4) (v : Fin k → ℝ) (u : ℝ) : Fin (4+m) → R4 :=
  MultiSoftPrefixes.momenta q (k+1) (Fin.snoc v u)

def slicePolarizations (q : Fin m → R4) (E : Fin m → Fin 2 → R4)
    (a : Fin (4+m) → Fin 2) (v : Fin k → ℝ) (u : ℝ) : Fin (4+m) → R4 :=
  fun i => MultiSoftPrefixes.polarizations q E (k+1) (Fin.snoc v u) i (a i)

theorem sliceParameter_continuous (v : Fin k → ℝ) :
    Continuous (fun u : ℝ => embed (m:=m) (k+1) (Fin.snoc v u)) :=
  (embed_continuous (k+1)).comp (continuous_const.finSnoc continuous_id)

theorem sliceMomenta_continuousAt (q : Fin m → R4) (v : Fin k → ℝ)
    (hn : dot (totalOutgoing q (ratioEnergy (embed k v))) ell ≠ 0) :
    ContinuousAt (sliceMomenta q v) 0 := by
  have hp := joint_momenta_continuousAt q (embed k v) hn
  have hs := (sliceParameter_continuous (m:=m) v).continuousAt (x := (0 : ℝ))
  have he : embed (m:=m) (k+1) (Fin.snoc v 0)=embed k v := embed_snoc_zero v
  rw [← he] at hp
  exact hp.comp (f := fun u : ℝ => embed (m:=m) (k+1) (Fin.snoc v u)) hs

theorem slicePolarizations_continuousAt (q : Fin m → R4) (E : Fin m → Fin 2 → R4)
    (a : Fin (4+m) → Fin 2) (v : Fin k → ℝ)
    (hn : dot (totalOutgoing q (ratioEnergy (embed k v))) ell ≠ 0) :
    ContinuousAt (slicePolarizations q E a v) 0 := by
  have hp := joint_polarizations_continuousAt q E (embed k v) hn
  have hs := (sliceParameter_continuous (m:=m) v).continuousAt (x := (0 : ℝ))
  have he : embed (m:=m) (k+1) (Fin.snoc v 0)=embed k v := embed_snoc_zero v
  have hh : ContinuousAt (fun u : ℝ => fullPolarizations q E (ratioEnergy (embed (k+1) (Fin.snoc v u)))) 0 := by
    rw [← he] at hp
    exact hp.comp (f := fun u : ℝ => embed (m:=m) (k+1) (Fin.snoc v u)) hs
  apply continuousAt_pi.mpr
  intro i
  exact continuousAt_pi.mp (continuousAt_pi.mp hh i) (a i)

theorem slice_recoilData (q : Fin m → R4) (E : Fin m → Fin 2 → R4) (a : Fin (4+m) → Fin 2)
    (hk : k<m) (v : Fin k → ℝ) (hq : ∀ i, dot (q i) (q i)=0)
    (hE : ∀ i b, dot (q i) (E i b)=0)
    (hn : dot (totalOutgoing q (ratioEnergy (embed k v))) ell ≠ 0) :
    ∀ᶠ u in 𝓝 (0 : ℝ), RecoilData (sliceMomenta q v) (slicePolarizations q E a v)
      (MultiSoftPrefixes.support m k) ((∏ j, v j) • q ⟨k,hk⟩) u := by
  have ho : Continuous (fun u : ℝ => totalOutgoing q (ratioEnergy (embed (k+1) (Fin.snoc v u)))) :=
    (outgoing_continuous q).comp (sliceParameter_continuous (m:=m) v)
  have hc : ContinuousAt (fun u : ℝ => dot (totalOutgoing q (ratioEnergy (embed (k+1) (Fin.snoc v u)))) ell) 0 :=
    continuousAt_dot _ _ 0 ho.continuousAt continuousAt_const
  have hne := hc.eventually_ne (by simpa only [embed_snoc_zero] using hn)
  filter_upwards [hne] with u hu
  refine ⟨hard_conservation q hk v u,?_⟩
  intro i _
  exact ⟨full_null q _ hq hu i,full_polarizations_transverse q E _ hE hu i (a i)⟩

#print axioms hard_conservation
#print axioms sliceMomenta_continuousAt
#print axioms slicePolarizations_continuousAt
#print axioms slice_recoilData
end Color.MultiSoftPrefixKinematics
