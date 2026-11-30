import GluonHardness.MultiSoftPrefixBoundary
import GluonHardness.MultiSoftPrefixNormalization

/-! Joint prefix extensions constructed on their active coordinate space. -/
noncomputable section
namespace Color.MultiSoftPrefixJoint
open FourGluonSeed TreeAmplitudeModel TreePartitions TreeSoftPowerBudget
open MultiSoftPrefixes MultiSoftJointChannels MultiSoftJointUnits MultiSoftWeightedUnits
open MultiSoftJointMomentum MultiSoftChannelUnits TreeJointRegularization TreeJointChannelBridge
open JointSoftRegularization Filter Topology
open scoped BigOperators
variable {m k : ℕ}

def prefixHard (hk : k ≤ m) (j : Fin k) : Finset (Fin (4+m)) :=
  TreeWeightedSoftBudget.hardSet (Fin.castLE hk j)

theorem prod_restrict {M : Type*} [CommMonoid M] (hk : k ≤ m) (f : Fin m → M)
    (hf : ∀ j, k ≤ j.val → f j=1) : (∏ j, f j)=∏ i : Fin k, f (Fin.castLE hk i) := by
  have he : (∏ i : Fin k, f (Fin.castLE hk i))=
      ∏ j ∈ Finset.univ.filter (fun j : Fin m => j.val<k), f j := by
    apply Finset.prod_bij (fun i _ => Fin.castLE hk i)
    · intro i _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,i.isLt⟩
    · intro i _ j _ hij
      exact Fin.ext (congrArg (fun x : Fin m => x.val) hij)
    · intro j hj
      exact ⟨⟨j.val,(Finset.mem_filter.mp hj).2⟩,Finset.mem_univ _,rfl⟩
    · intro i _
      rfl
  rw [he]
  symm
  apply Finset.prod_subset (Finset.filter_subset _ _)
  intro j _ hj
  apply hf
  have hn : ¬j.val<k := by simpa using hj
  omega

theorem monomial_embed (hk : k ≤ m) (d : Exponent m)
    (hd : ∀ j, k ≤ j.val → d j=0) (v : Parameter k) :
    monomial d (embed k v)=monomial (fun j : Fin k => d (Fin.castLE hk j)) v := by
  unfold monomial
  rw [prod_restrict hk _ (by intro j hj; rw [hd j hj,zpow_zero])]
  apply Finset.prod_congr rfl
  intro j _
  simp only [embed,Fin.coe_castLE,j.isLt,dif_pos]

theorem channelMonomial_embed (hk : k ≤ m) (A : Finset (Fin (4+m)))
    (hd : ∀ j : Fin m, k ≤ j.val → channelPower A j=0) (v : Parameter k) :
    channelMonomial A (embed k v)=
      monomial (subsetExponent (prefixHard hk) (fun j => 3+j.val) A) v := by
  rw [actual_monomial]
  have hz : ∀ j : Fin m, k ≤ j.val →
      subsetExponent TreeWeightedSoftBudget.hardSet (fun j => 3+j.val) A j=0 := by
    intro j hj
    change TreeSoftPowerBudget.denominatorWeight _ _ = 0
    rw [← channelPower_cast A j,hd j hj]
    rfl
  rw [monomial_embed hk _ hz]
  rfl

def prefix_unit (q : Fin m → R4) (hq : DirectionSeparation q) (hk : k ≤ m)
    (A : Finset (Fin (4+m))) (hsub : A ⊆ support m k) (hA : 2 ≤ A.card)
    (hhi : A.card ≤ 2+k) (hr : (0 : Fin (4+m)) ∉ A) :
    UnitFactor (fun v : Parameter k => dot (subsetMomentum (MultiSoftPrefixes.momenta q k v) A)
      (subsetMomentum (MultiSoftPrefixes.momenta q k v) A))
      (subsetExponent (prefixHard hk) (fun j => 3+j.val) A) := by
  have hAc : 2 ≤ Aᶜ.card := by rw [Finset.card_compl,Fintype.card_fin]; omega
  let V := Classical.choose (rooted_joint_unit q hq A hA hAc hr)
  have hv := Classical.choose_spec (rooted_joint_unit q hq A hA hAc hr)
  have hV := hv.1
  have hV0 := hv.2.1
  have hfactor := hv.2.2
  have he : ContinuousAt (embed (m:=m) k) (0 : Parameter k) := (embed_continuous k).continuousAt
  have hc : ContinuousAt (fun v : Parameter k => V (embed k v)) 0 := by
    apply ContinuousAt.comp (f := embed k) (g := V) (x := 0) _ he
    simpa only [embed_zero] using hV
  refine ⟨fun v => V (embed k v),hc,by simpa only [embed_zero] using hV0,?_⟩
  have hf := (MultiSoftPrefixBoundary.embed_tendsto (m:=m) (k:=k)).eventually hfactor
  filter_upwards [hf.filter_mono nhdsWithin_le_nhds] with v hv
  rw [channelMonomial_embed hk A (MultiSoftPrefixRegularity.inactive_power_zero A hsub hA hhi),
    actual_channel] at hv
  exact hv

theorem pullback_continuousAt {V : Type*} [TopologicalSpace V]
    (F : Parameter m → V) (hF : ContinuousAt F 0) :
    ContinuousAt (fun v : Parameter k => F (embed k v)) 0 := by
  apply ContinuousAt.comp (f := embed k) (g := F) (x := 0) _ (embed_continuous k).continuousAt
  simpa only [embed_zero] using hF

theorem cubic_inactive (S : Finset (Fin (4+m))) (T U : TreeAmplitudeModel.Tree (4+m))
    (hT : TreeAmplitudeModel.Tree.cubic T U ∈ diagrams S) (hsub : S ⊆ support m k)
    (j : Fin m) (hj : k ≤ j.val) : cubicExponent TreeWeightedSoftBudget.hardSet (.cubic T U) j=0 := by
  have hs := hsub.trans (MultiSoftPrefixRegularity.support_subset_hard j hj)
  have hn : S.Nonempty := by
    have he := ((mem_diagrams _ _).mp hT).2.2
    rw [← he]
    exact tree_leafset_nonempty _
  rw [cubicExponent,diagram_hardCount _ S (⟨.cubic T U,hT⟩ : Diagram S),Finset.inter_eq_left.mpr hs]
  exact if_neg (ne_of_gt (Finset.card_pos.mpr hn))

theorem prefix_cubic_monomial (hk : k ≤ m) (S : Finset (Fin (4+m)))
    (T U : TreeAmplitudeModel.Tree (4+m)) (hT : TreeAmplitudeModel.Tree.cubic T U ∈ diagrams S)
    (hsub : S ⊆ support m k) (v : Parameter k) :
    monomial (cubicExponent (prefixHard hk) (.cubic T U)) v =
      monomial (cubicExponent TreeWeightedSoftBudget.hardSet (.cubic T U)) (embed k v) :=
  (monomial_embed hk _ (cubic_inactive S T U hT hsub) v).symm

theorem prefix_momentumFactor (q : Fin m → R4) (hk : k ≤ m) (S : Finset (Fin (4+m)))
    (T U : TreeAmplitudeModel.Tree (4+m)) (hT : TreeAmplitudeModel.Tree.cubic T U ∈ diagrams S)
    (hsub : S ⊆ support m k) :
    Nonempty (MomentumFactor (MultiSoftPrefixes.momenta q k) T U
      (cubicExponent (prefixHard hk) (.cubic T U))) := by
  have hch := cubic_children S T U hT
  have hsubT : T.leaves.toFinset ⊆ S := by rw [← hch.2.2.2.1]; exact Finset.subset_union_left
  have hsubU : U.leaves.toFinset ⊆ S := by rw [← hch.2.2.2.1]; exact Finset.subset_union_right
  have hmT (v : Parameter k) : T.momentum (MultiSoftPrefixes.momenta q k v) =
      ∑ i ∈ T.leaves.toFinset,MultiSoftJointMomentum.actualMomenta q (embed k v) i :=
    diagram_momentum _ (⟨T,hch.1⟩ : Diagram _)
  have hmU (v : Parameter k) : U.momentum (MultiSoftPrefixes.momenta q k v) =
      ∑ i ∈ U.leaves.toFinset,MultiSoftJointMomentum.actualMomenta q (embed k v) i :=
    diagram_momentum _ (⟨U,hch.2.1⟩ : Diagram _)
  by_cases hz : (TreeThresholdWeights.seedPart S).card=0
  · have hc := MultiSoftChannelUnits.parts_card (sumLabels S)
    rw [sumLabels_card,hardPart_sumLabels_card,softPart_sumLabels,hz,zero_add] at hc
    have hnS : S.Nonempty := (tree_leafset_nonempty T).mono hsubT
    have hn : (TreeThresholdWeights.softPart S).Nonempty :=
      Finset.card_pos.mp (by rw [← hc]; exact Finset.card_pos.mpr hnS)
    let a := (TreeThresholdWeights.softPart S).min' hn
    have ha : a ∈ TreeThresholdWeights.softPart S := Finset.min'_mem _ _
    have hmin : ∀ i ∈ TreeThresholdWeights.softPart S, a ≤ i := fun i hi => Finset.min'_le _ _ hi
    have hzeroT : (TreeThresholdWeights.seedPart T.leaves.toFinset).card=0 := by
      have hc := Finset.card_le_card (seedPart_mono hsubT); omega
    have hzeroU : (TreeThresholdWeights.seedPart U.leaves.toFinset).card=0 := by
      have hc := Finset.card_le_card (seedPart_mono hsubU); omega
    have hminT : ∀ i ∈ TreeThresholdWeights.softPart T.leaves.toFinset, a ≤ i :=
      fun i hi => hmin i (softPart_mono hsubT hi)
    have hminU : ∀ i ∈ TreeThresholdWeights.softPart U.leaves.toFinset, a ≤ i :=
      fun i hi => hmin i (softPart_mono hsubU hi)
    refine ⟨⟨fun v => softTail q (TreeThresholdWeights.softPart T.leaves.toFinset) a (embed k v),
      fun v => softTail q (TreeThresholdWeights.softPart U.leaves.toFinset) a (embed k v),
      pullback_continuousAt _ (softTail_continuous _ _ _).continuousAt,
      pullback_continuousAt _ (softTail_continuous _ _ _).continuousAt,?_,?_⟩⟩
    · exact Filter.Eventually.of_forall (fun v => by
        rw [hmT,prefix_cubic_monomial hk S T U hT hsub,
          pure_cubic_monomial S T U hT a hz ha hmin,
          subset_pure_sum q _ hzeroT,softSum_factor q _ a hminT])
    · exact Filter.Eventually.of_forall (fun v => by
        rw [hmU,prefix_cubic_monomial hk S T U hT hsub,
          pure_cubic_monomial S T U hT a hz ha hmin,
          subset_pure_sum q _ hzeroU,softSum_factor q _ a hminU])
  · have he : cubicExponent (prefixHard hk) (.cubic T U)=0 := by
      funext j
      exact congrFun (hard_cubic_exponent S T U hT (Nat.pos_of_ne_zero hz)) (Fin.castLE hk j)
    refine ⟨⟨fun v => ∑ i ∈ T.leaves.toFinset,MultiSoftJointMomentum.actualMomenta q (embed k v) i,
      fun v => ∑ i ∈ U.leaves.toFinset,MultiSoftJointMomentum.actualMomenta q (embed k v) i,
      pullback_continuousAt _ (subset_sum_continuousAt q _),
      pullback_continuousAt _ (subset_sum_continuousAt q _),?_,?_⟩⟩
    · exact Filter.Eventually.of_forall (fun v => by rw [he,monomial_zero,one_smul,hmT])
    · exact Filter.Eventually.of_forall (fun v => by rw [he,monomial_zero,one_smul,hmU])

theorem prefixHard_subset (hk : k ≤ m) (j : Fin k) : prefixHard hk j ⊆ support m k := by
  intro i hi
  have hfin : i < (⟨4+j.val,by omega⟩ : Fin (4+m)) := Finset.mem_Iio.mp hi
  have hi' : i.val < 4+j.val := hfin
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩

theorem prefix_hard_card (hk : k ≤ m) (j : Fin k) :
    (((support m k).erase 0) ∩ prefixHard hk j).card=3+j.val := by
  have he : ((support m k).erase 0) ∩ prefixHard hk j=(prefixHard hk j).erase 0 := by
    ext i
    simp only [Finset.mem_inter,Finset.mem_erase]
    constructor
    · exact fun h => ⟨h.1.1,h.2⟩
    · exact fun h => ⟨⟨h.1,prefixHard_subset hk j h.2⟩,h.2⟩
  rw [he,prefixHard,Finset.card_erase_of_mem (TreeWeightedSoftBudget.root_mem (Fin.castLE hk j)),
    TreeWeightedSoftBudget.hardSet_card]
  simp only [Fin.coe_castLE]
  omega

theorem prefix_support_erase_card (hk : k ≤ m) : ((support m k).erase 0).card=3+k := by
  rw [Finset.card_erase_of_mem MultiSoftPrefixBoundary.zero_mem_support,support_card hk]
  omega

theorem prefix_soft_card (hk : k ≤ m) (j : Fin k) :
    (((support m k).erase 0) \ prefixHard hk j).card=k-j.val := by
  have hc := Finset.card_sdiff_add_card_inter ((support m k).erase 0) (prefixHard hk j)
  rw [prefix_hard_card hk j,prefix_support_erase_card hk] at hc
  omega

theorem prefix_threshold_budget (hk : k ≤ m) (j : Fin k)
    (T : Diagram ((support m k).erase 0)) :
    amputatedPoleCost (prefixHard hk j) (3+j.val) T.val ≤ (k : ℤ)-j.val := by
  have hh := diagram_amputatedPoleCost_bound (prefixHard hk j) ((support m k).erase 0)
    (by rw [prefix_hard_card hk j]; omega) T
  rw [prefix_hard_card hk j,prefix_soft_card hk j] at hh
  simpa only [Nat.cast_sub (Nat.le_of_lt j.isLt)] using hh

theorem prefix_all_factored (q : Fin m → R4) (hq : DirectionSeparation q) (hk : k ≤ m) :
    ∀ T : Diagram ((support m k).erase 0),
      AmputatedFactoredTree (prefixHard hk) (fun j => 3+j.val) (MultiSoftPrefixes.momenta q k) T.val := by
  intro T
  apply diagram_amputated_factored_of_data _ _ _ _ T.val T.property
  · intro A hsub hcard hlt
    have hs : A ⊆ support m k := hsub.trans (Finset.erase_subset _ _)
    have hhi : A.card ≤ 2+k := by rw [prefix_support_erase_card hk] at hlt; omega
    have hr : (0 : Fin (4+m)) ∉ A := fun h0 => Finset.notMem_erase _ _ (hsub h0)
    exact ⟨prefix_unit q hq hk A hs hcard hhi hr⟩
  · intro A hsub U V hv
    exact prefix_momentumFactor q hk A U V hv (hsub.trans (Finset.erase_subset _ _))

def prefix_current_regularized (q : Fin m → R4) (hq : DirectionSeparation q) (hk : k ≤ m)
    (ε : Parameter k → Fin (4+m) → R4) (c : Fin (4+m) → ColorIndex)
    (hε : ContinuousAt ε 0) :
    Regularized (fun v => amputatedCurrent (MultiSoftPrefixes.momenta q k v) (ε v) c
      ((support m k).erase 0)) (softAllowance k) :=
  amputatedCurrent_regularized (prefixHard hk) (fun j => 3+j.val)
    (MultiSoftPrefixes.momenta q k) ε c hε _ _ (prefix_all_factored q hq hk)
    (fun T j => prefix_threshold_budget hk j T)

theorem prefix_polarizations_continuousAt (q : Fin m → R4) (E : Fin m → Fin 2 → R4)
    (a : Fin (4+m) → Fin 2) :
    ContinuousAt (fun v : Parameter k => fun i => MultiSoftPrefixes.polarizations q E k v i (a i)) 0 := by
  have hp := MultiSoftPrefixKinematics.joint_polarizations_continuousAt q E 0 (by
    rw [outgoing_zero]
    norm_num [MultiSoftRecoil.base,MultiSoftRecoil.ell,dot,Matrix.cons_val_two,Matrix.cons_val_three])
  have hh := pullback_continuousAt _ hp (k:=k)
  exact continuousAt_pi.mpr (fun i => continuousAt_pi.mp (continuousAt_pi.mp hh i) (a i))

def prefix_amplitude_regularized (q : Fin m → R4) (E : Fin m → Fin 2 → R4)
    (a : Fin (4+m) → Fin 2) (c : Fin (4+m) → ColorIndex)
    (hq : DirectionSeparation q) (hk : k ≤ m) :
    Regularized (fun v : Parameter k => MultiSoftPrefixBoundary.prefixAmplitude q E a c k v) (softAllowance k) := by
  let ε := fun v : Parameter k => fun i => MultiSoftPrefixes.polarizations q E k v i (a i)
  have hε : ContinuousAt ε 0 := prefix_polarizations_continuousAt q E a
  let hR := prefix_current_regularized q hq hk ε c hε
  refine ⟨fun v => -(Complex.I^((support m k).card-3)) *
    (dot (ε v 0) (hR.regular v (c 0)) : ℂ),?_,?_⟩
  · exact continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp
      (MultiSoftJointChannels.continuousAt_dot _ _ 0 (continuousAt_pi.mp hε 0)
        (continuousAt_pi.mp hR.continuous (c 0))))
  · filter_upwards [hR.equation] with v hv
    unfold MultiSoftPrefixBoundary.prefixAmplitude TreeRootIndependence.supportedAmplitude
    rw [hv]
    simp only [Pi.smul_apply,TreeAmplitudeModel.dot_smul_right,Complex.ofReal_mul,Complex.real_smul]
    dsimp only [ε]
    ring

theorem prefix_amplitude_removable (q : Fin m → R4) (E : Fin m → Fin 2 → R4)
    (a : Fin (4+m) → Fin 2) (c : Fin (4+m) → ColorIndex)
    (hq : DirectionSeparation q) (hk : k ≤ m) :
    ∃ B : Parameter k → ℂ, ContinuousAt B 0 ∧ ∀ᶠ v in punctured k,
      ((∏ i : Fin k, MultiSoftRecoil.ratioEnergy v i : ℝ) : ℂ)*
        MultiSoftPrefixBoundary.prefixAmplitude q E a c k v=B v := by
  obtain ⟨B,hB,hEq⟩ := (prefix_amplitude_regularized q E a c hq hk).removable (fun _ => le_refl _)
  refine ⟨B,hB,?_⟩
  filter_upwards [hEq] with v hv
  rw [show (∏ i : Fin k, MultiSoftRecoil.ratioEnergy v i)=monomial (softAllowance k) v from
    MultiSoftPrefixNormalization.energyProduct_eq_monomial v]
  simpa only [Complex.real_smul] using hv

theorem prefix_amplitude_joint_limit (q : Fin m → R4) (E : Fin m → Fin 2 → R4)
    (a : Fin (4+m) → Fin 2) (c : Fin (4+m) → ColorIndex)
    (hq : DirectionSeparation q) (hk : k ≤ m) :
    ∃ L : ℂ, Tendsto (fun v : Parameter k =>
      ((∏ i : Fin k, MultiSoftRecoil.ratioEnergy v i : ℝ) : ℂ)*
        MultiSoftPrefixBoundary.prefixAmplitude q E a c k v) (punctured k) (𝓝 L) := by
  let hR := prefix_amplitude_regularized q E a c hq hk
  refine ⟨(hR.raise (fun _ => le_refl _)).regular 0,?_⟩
  have he : (fun v : Parameter k => ((∏ i : Fin k, MultiSoftRecoil.ratioEnergy v i : ℝ) : ℂ)*
      MultiSoftPrefixBoundary.prefixAmplitude q E a c k v) =
      (fun v => monomial (softAllowance k) v • MultiSoftPrefixBoundary.prefixAmplitude q E a c k v) := by
    funext v
    rw [show (∏ i : Fin k, MultiSoftRecoil.ratioEnergy v i)=monomial (softAllowance k) v from
      MultiSoftPrefixNormalization.energyProduct_eq_monomial v]
    simp only [Complex.real_smul]
  rw [he]
  exact hR.joint_limit (fun _ => le_refl _)

#print axioms prefix_amplitude_regularized
#print axioms prefix_amplitude_removable
#print axioms prefix_amplitude_joint_limit
#print axioms prefix_momentumFactor
#print axioms prefix_unit
end Color.MultiSoftPrefixJoint
