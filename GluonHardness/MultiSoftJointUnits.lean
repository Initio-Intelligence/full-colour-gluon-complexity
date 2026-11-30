import GluonHardness.MultiSoftWeightedUnits
import GluonHardness.MultiSoftJointChannels

/-! Joint channel monomials use exactly the threshold weights of the actual tree budget. -/
noncomputable section
namespace Color.MultiSoftJointUnits
open TreeSoftPowerBudget TreeThresholdWeights MultiSoftWeightedUnits
open MultiSoftJointChannels MultiSoftChannelUnits Filter Topology
open scoped BigOperators

def channelPower {m : ℕ} (A : Finset (Fin (4+m))) (j : Fin m) : ℕ :=
  (denominatorWeight (3+j.val) (A ∩ TreeWeightedSoftBudget.hardSet j).card).toNat

theorem channelPower_cast {m : ℕ} (A : Finset (Fin (4+m))) (j : Fin m) :
    (channelPower A j : ℤ)=denominatorWeight (3+j.val) (A ∩ TreeWeightedSoftBudget.hardSet j).card :=
  TreeChannelClassification.denominatorWeight_natCast _ _

def channelMonomial {m : ℕ} (A : Finset (Fin (4+m))) (t : Ratios m) : ℝ :=
  ∏ j, t j ^ channelPower A j

theorem initial_monomial {m : ℕ} (t : Ratios m) (a : Fin m) :
    (∏ j : Fin m, t j ^ (if j ≤ a then 1 else 0 : ℕ))=MultiSoftRecoil.ratioEnergy t a := by
  have he (j : Fin m) : t j ^ (if j ≤ a then 1 else 0 : ℕ) = if j ≤ a then t j else 1 := by
    split_ifs <;> simp
  simp_rw [he]
  rw [← Finset.prod_filter]
  have hf : Finset.univ.filter (fun j : Fin m => j ≤ a) = Finset.Iic a := by ext j; simp
  rw [hf]
  rfl

theorem pure_monomial {m : ℕ} (A : Finset (Fin (4+m))) (a b : Fin m)
    (hA : (seedPart A).card=0) (ha : a ∈ softPart A) (hab : a < b)
    (hbI : b ∈ (softPart A).erase a) (hb : ∀ i ∈ (softPart A).erase a, b ≤ i)
    (t : Ratios m) : channelMonomial A t=MultiSoftRecoil.ratioEnergy t a*MultiSoftRecoil.ratioEnergy t b := by
  have he (j : Fin m) : channelPower A j=
      (if j ≤ a then 1 else 0 : ℕ)+(if j ≤ b then 1 else 0) := by
    rw [channelPower,threshold_card,hA,zero_add,pure_weight_pointwise _ a b j ha hab hbI hb]
    split_ifs <;> rfl
  simp_rw [channelMonomial,he,pow_add]
  rw [Finset.prod_mul_distrib,initial_monomial,initial_monomial]

theorem one_monomial {m : ℕ} (A : Finset (Fin (4+m))) (a : Fin m)
    (hA : (seedPart A).card=1) (ha : a ∈ softPart A) (hm : ∀ i ∈ softPart A, a ≤ i)
    (t : Ratios m) : channelMonomial A t=MultiSoftRecoil.ratioEnergy t a := by
  have he (j : Fin m) : channelPower A j=(if j ≤ a then 1 else 0 : ℕ) := by
    rw [channelPower,threshold_card,hA,one_weight_pointwise _ a j ha hm]
    split_ifs <;> rfl
  simp_rw [channelMonomial,he]
  exact initial_monomial t a

theorem two_monomial {m : ℕ} (A : Finset (Fin (4+m))) (hA : (seedPart A).card=2)
    (t : Ratios m) : channelMonomial A t=1 := by
  simp [channelMonomial,channelPower,threshold_card,hA,two_weight_pointwise]

theorem three_monomial {m : ℕ} (A : Finset (Fin (4+m))) (a : Fin m)
    (hA : (seedPart A).card=3) (ha : a ∈ (softPart A)ᶜ) (hm : ∀ i ∈ (softPart A)ᶜ, a ≤ i)
    (t : Ratios m) : channelMonomial A t=MultiSoftRecoil.ratioEnergy t a := by
  have he (j : Fin m) : channelPower A j=(if j ≤ a then 1 else 0 : ℕ) := by
    rw [channelPower,threshold_card,hA,three_weight_pointwise _ a j ha hm]
    split_ifs <;> rfl
  simp_rw [channelMonomial,he]
  exact initial_monomial t a

theorem pure_labels {m : ℕ} (A : Finset (Fin (4+m))) (hA : (seedPart A).card=0) :
    sumLabels A=MultiSoftLeadingPowers.softSet (softPart A) := by
  have he : MultiSoftLeadingPowers.hardPart (sumLabels A)=∅ := Finset.card_eq_zero.mp (by
    rw [hardPart_sumLabels_card]; exact hA)
  have hp := MultiSoftLeadingPowers.parts_union (sumLabels A)
  simp only [he,MultiSoftLeadingPowers.hardSet,Finset.map_empty,Finset.empty_union,softPart_sumLabels] at hp
  exact hp.symm

theorem one_labels {m : ℕ} (A : Finset (Fin (4+m))) (h : Fin 4)
    (he : MultiSoftLeadingPowers.hardPart (sumLabels A)={h}) :
    sumLabels A=insert (.inl h) (MultiSoftLeadingPowers.softSet (softPart A)) := by
  have hp := MultiSoftLeadingPowers.parts_union (sumLabels A)
  simp only [he,MultiSoftLeadingPowers.hardSet,Finset.map_singleton,
    MultiSoftLeadingPowers.inlEmbedding,Function.Embedding.coeFn_mk,
    Finset.singleton_union,softPart_sumLabels] at hp
  exact hp.symm

theorem exists_joint_unit {m : ℕ} (q : Fin m → FourGluonSeed.R4)
    (hq : DirectionSeparation q) (A : Finset (Fin (4+m)))
    (hA : 2 ≤ A.card) (hAc : 2 ≤ Aᶜ.card) (hseed : (seedPart A).card ≤ 3) :
    ∃ V : Ratios m → ℝ, ContinuousAt V 0 ∧ V 0 ≠ 0 ∧
      ∀ᶠ t in 𝓝 (0 : Ratios m), channel q (sumLabels A) t=channelMonomial A t*V t := by
  have hc := parts_card (sumLabels A)
  rw [sumLabels_card,hardPart_sumLabels_card,softPart_sumLabels] at hc
  by_cases hz : (seedPart A).card=0
  · obtain ⟨a,b,ha,hb,hab,hmin⟩ := first_two (softPart A) (by omega)
    refine ⟨pureUnit q (softPart A) a b,pureUnit_continuousAt _ _ _ _,?_,?_⟩
    · rw [pureUnit_zero q _ a b hab hb hmin]
      exact mul_ne_zero (by norm_num) (hq.pair a b (ne_of_lt hab))
    · apply Filter.Eventually.of_forall
      intro t
      rw [pure_labels A hz,pure_monomial A a b hz ha hab hb hmin]
      exact pure_factor q _ a b ha hab hmin (hq.null a) t
  · by_cases ho : (seedPart A).card=1
    · obtain ⟨h,he⟩ := Finset.card_eq_one.mp (show (MultiSoftLeadingPowers.hardPart (sumLabels A)).card=1 by
        rw [hardPart_sumLabels_card]; exact ho)
      have hn : (softPart A).Nonempty := Finset.card_pos.mp (by omega)
      let a := (softPart A).min' hn
      have ha : a ∈ softPart A := Finset.min'_mem _ _
      have hm : ∀ i ∈ softPart A, a ≤ i := fun i hi => Finset.min'_le _ _ hi
      refine ⟨oneUnit q (softPart A) h a,oneUnit_continuousAt _ _ _ _,?_,?_⟩
      · rw [oneUnit_zero q _ h a ha hm]
        exact mul_ne_zero (by norm_num) (hq.hard h a)
      · filter_upwards [one_factor q (softPart A) h a hm hq.null] with t ht
        rw [one_labels A h he,one_monomial A a ho ha hm]
        exact ht
    · by_cases ht : (seedPart A).card=2
      · refine ⟨channel q (sumLabels A),channel_continuousAt _ _,?_,?_⟩
        · rw [channel_zero]
          exact hard_pair_sum_nonzero _ (by rw [hardPart_sumLabels_card]; exact ht)
        · exact Filter.Eventually.of_forall (fun t => by rw [two_monomial A ht,one_mul])
      · have hthree : (seedPart A).card=3 := by omega
        have hh : (MultiSoftLeadingPowers.hardPart (sumLabels Aᶜ)).card=1 := by
          rw [sumLabels_compl,hardPart_compl,Finset.card_compl,Fintype.card_fin,hardPart_sumLabels_card,hthree]
        obtain ⟨h,he⟩ := Finset.card_eq_one.mp hh
        have hcc := parts_card (sumLabels Aᶜ)
        rw [sumLabels_card,hh,softPart_sumLabels,softPart_compl] at hcc
        have hn : ((softPart A)ᶜ).Nonempty := Finset.card_pos.mp (by omega)
        let a := ((softPart A)ᶜ).min' hn
        have ha : a ∈ (softPart A)ᶜ := Finset.min'_mem _ _
        have hm : ∀ i ∈ (softPart A)ᶜ, a ≤ i := fun i hi => Finset.min'_le _ _ hi
        refine ⟨oneUnit q (softPart A)ᶜ h a,oneUnit_continuousAt _ _ _ _,?_,?_⟩
        · rw [oneUnit_zero q _ h a ha hm]
          exact mul_ne_zero (by norm_num) (hq.hard h a)
        · filter_upwards [one_factor q (softPart A)ᶜ h a hm hq.null] with t ht
          rw [← channel_complement q (sumLabels A),← sumLabels_compl,one_labels Aᶜ h he,
            softPart_compl,three_monomial A a hthree ha hm]
          exact ht

theorem rooted_joint_unit {m : ℕ} (q : Fin m → FourGluonSeed.R4)
    (hq : DirectionSeparation q) (A : Finset (Fin (4+m)))
    (hA : 2 ≤ A.card) (hAc : 2 ≤ Aᶜ.card) (hroot : (0 : Fin (4+m)) ∉ A) :
    ∃ V : Ratios m → ℝ, ContinuousAt V 0 ∧ V 0 ≠ 0 ∧
      ∀ᶠ t in 𝓝 (0 : Ratios m), channel q (sumLabels A) t=channelMonomial A t*V t :=
  exists_joint_unit q hq A hA hAc (seedPart_card_le_three A hroot)

#print axioms exists_joint_unit
#print axioms rooted_joint_unit
#print axioms pure_monomial
end Color.MultiSoftJointUnits
