import GluonHardness.TreeThresholdWeights
import GluonHardness.MultiSoftChannelUnits

/-! Identify the exact channel monomial exponent with the summed tree threshold weight. -/
noncomputable section
namespace Color.MultiSoftWeightedUnits
open MultiSoftPolynomial MultiSoftLeadingPowers MultiSoftChannelUnits
open RealDirectionGeneric Polynomial

 def sumLabels {m : ℕ} (A : Finset (Fin (4+m))) : Finset (Fin 4 ⊕ Fin m) :=
  A.map finSumFinEquiv.symm.toEmbedding

theorem mem_sumLabels {m : ℕ} (A : Finset (Fin (4+m))) (i : Fin 4 ⊕ Fin m) :
    i ∈ sumLabels A ↔ finSumFinEquiv i ∈ A := by
  constructor
  · intro hi
    obtain ⟨j,hj,hji⟩ := Finset.mem_map.mp hi
    rw [← hji]
    simpa using hj
  · intro hi
    exact Finset.mem_map.mpr ⟨finSumFinEquiv i,hi,finSumFinEquiv.symm_apply_apply i⟩

theorem sumLabels_card {m : ℕ} (A : Finset (Fin (4+m))) : (sumLabels A).card=A.card :=
  Finset.card_map _

theorem sumLabels_compl {m : ℕ} (A : Finset (Fin (4+m))) : sumLabels Aᶜ=(sumLabels A)ᶜ := by
  ext i
  simp only [mem_sumLabels,Finset.mem_compl]

theorem softPart_sumLabels {m : ℕ} (A : Finset (Fin (4+m))) :
    softPart (sumLabels A)=TreeThresholdWeights.softPart A := by
  ext i
  simp [softPart,TreeThresholdWeights.softPart,mem_sumLabels,softLabel]
  exact ⟨fun hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,
    fun hi => (Finset.mem_filter.mp hi).2⟩

theorem hardPart_sumLabels_card {m : ℕ} (A : Finset (Fin (4+m))) :
    (hardPart (sumLabels A)).card=(TreeThresholdWeights.seedPart A).card := by
  apply Finset.card_bij (fun i _ => hardLabel m i)
  · intro i hi
    have hm : hardLabel m i ∈ A := (mem_sumLabels A (.inl i)).mp (Finset.mem_filter.mp hi).2
    exact Finset.mem_filter.mpr ⟨hm,by simp [hardLabel]⟩
  · intro i _ j _ he
    exact hardLabel_injective m he
  · intro x hx
    obtain ⟨hx,hv⟩ := Finset.mem_filter.mp hx
    let i : Fin 4 := ⟨x.val,hv⟩
    have he : hardLabel m i=x := by apply Fin.ext; rfl
    refine ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ i,?_⟩,he⟩
    apply (mem_sumLabels A (.inl i)).mpr
    change hardLabel m i ∈ A
    rw [he]
    exact hx

theorem exists_weighted_unit {m : ℕ} (q : Fin m → FourGluonSeed.R4)
    (hq : DirectionSeparation q) (A : Finset (Fin (4+m)))
    (hA : 2 ≤ A.card) (hAc : 2 ≤ Aᶜ.card) (hseed : (TreeThresholdWeights.seedPart A).card ≤ 3) :
    ∃ U : ℝ[X], channelNumerator q (sumLabels A)=
      (Polynomial.X : ℝ[X])^(TreeThresholdWeights.denominatorSum A).toNat*U ∧ U.eval 0 ≠ 0 := by
  have hc := parts_card (sumLabels A)
  rw [sumLabels_card,hardPart_sumLabels_card,softPart_sumLabels] at hc
  by_cases hz : (TreeThresholdWeights.seedPart A).card=0
  · have he : hardPart (sumLabels A)=∅ := Finset.card_eq_zero.mp (by
      rw [hardPart_sumLabels_card]; exact hz)
    obtain ⟨a,b,ha,hb,hab,hmin⟩ := first_two (TreeThresholdWeights.softPart A) (by omega)
    have hd : (TreeThresholdWeights.denominatorSum A).toNat=a.val+b.val+2 := by
      rw [TreeThresholdWeights.pure_denominatorSum A a b hz ha hab hb hmin]
      omega
    refine ⟨pureUnit q (TreeThresholdWeights.softPart A) a b,?_,?_⟩
    · rw [channel_pure_of_parts q (sumLabels A) he,softPart_sumLabels,hd]
      exact pure_channel_factor q _ a b ha hab hmin (hq.null a)
    · rw [pureUnit_zero q _ a b hab hb hmin]
      exact mul_ne_zero (by norm_num) (hq.pair a b (ne_of_lt hab))
  · by_cases ho : (TreeThresholdWeights.seedPart A).card=1
    · obtain ⟨h,he⟩ := Finset.card_eq_one.mp (show (hardPart (sumLabels A)).card=1 by
        rw [hardPart_sumLabels_card]; exact ho)
      have hn : (TreeThresholdWeights.softPart A).Nonempty := Finset.card_pos.mp (by omega)
      let a := (TreeThresholdWeights.softPart A).min' hn
      have ha : a ∈ TreeThresholdWeights.softPart A := Finset.min'_mem _ _
      have hm : ∀ i ∈ TreeThresholdWeights.softPart A, a ≤ i := fun i hi => Finset.min'_le _ _ hi
      have hd : (TreeThresholdWeights.denominatorSum A).toNat=a.val+1 := by
        rw [TreeThresholdWeights.one_denominatorSum A a ho ha hm]
        omega
      refine ⟨oneUnit q (TreeThresholdWeights.softPart A) h a,?_,?_⟩
      · rw [channel_one_of_parts q (sumLabels A) h he,softPart_sumLabels,hd]
        exact one_channel_factor q _ h a hm
      · rw [oneUnit_zero q _ h a ha hm]
        exact mul_ne_zero (by norm_num) (hq.hard h a)
    · by_cases ht : (TreeThresholdWeights.seedPart A).card=2
      · refine ⟨channelNumerator q (sumLabels A),?_,?_⟩
        · rw [TreeThresholdWeights.two_denominatorSum A ht]
          simp
        · exact mixed_channel_unit q _ (hard_pair_sum_nonzero _ (by
            rw [hardPart_sumLabels_card]; exact ht))
      · have hthree : (TreeThresholdWeights.seedPart A).card=3 := by omega
        have hh : (hardPart (sumLabels Aᶜ)).card=1 := by
          rw [sumLabels_compl,hardPart_compl,Finset.card_compl,Fintype.card_fin,hardPart_sumLabels_card,hthree]
        obtain ⟨h,he⟩ := Finset.card_eq_one.mp hh
        have hcc := parts_card (sumLabels Aᶜ)
        rw [sumLabels_card,hh,softPart_sumLabels,TreeThresholdWeights.softPart_compl] at hcc
        have hn : ((TreeThresholdWeights.softPart A)ᶜ).Nonempty := Finset.card_pos.mp (by omega)
        let a := ((TreeThresholdWeights.softPart A)ᶜ).min' hn
        have ha : a ∈ (TreeThresholdWeights.softPart A)ᶜ := Finset.min'_mem _ _
        have hm : ∀ i ∈ (TreeThresholdWeights.softPart A)ᶜ, a ≤ i := fun i hi => Finset.min'_le _ _ hi
        have hd : (TreeThresholdWeights.denominatorSum A).toNat=a.val+1 := by
          rw [TreeThresholdWeights.three_denominatorSum A a hthree ha hm]
          omega
        refine ⟨oneUnit q (TreeThresholdWeights.softPart A)ᶜ h a,?_,?_⟩
        · rw [← channel_complement q (sumLabels A),← sumLabels_compl,
            channel_one_of_parts q (sumLabels Aᶜ) h he,softPart_sumLabels,
            TreeThresholdWeights.softPart_compl,hd]
          exact one_channel_factor q _ h a hm
        · rw [oneUnit_zero q _ h a ha hm]
          exact mul_ne_zero (by norm_num) (hq.hard h a)

theorem seedPart_card_le_three {m : ℕ} (A : Finset (Fin (4+m)))
    (hroot : (0 : Fin (4+m)) ∉ A) : (TreeThresholdWeights.seedPart A).card ≤ 3 := by
  rw [← hardPart_sumLabels_card]
  have hs : hardPart (sumLabels A) ⊆ Finset.univ.erase (0 : Fin 4) := by
    intro i hi
    refine Finset.mem_erase.mpr ⟨?_,Finset.mem_univ i⟩
    intro he
    subst i
    have hh := (mem_sumLabels A (.inl 0)).mp (Finset.mem_filter.mp hi).2
    change (0 : Fin (4+m)) ∈ A at hh
    exact hroot hh
  have hc := Finset.card_le_card hs
  simpa using hc

theorem rooted_channel_unit {m : ℕ} (q : Fin m → FourGluonSeed.R4)
    (hq : DirectionSeparation q) (A : Finset (Fin (4+m)))
    (hA : 2 ≤ A.card) (hAc : 2 ≤ Aᶜ.card) (hroot : (0 : Fin (4+m)) ∉ A) :
    ∃ U : ℝ[X], channelNumerator q (sumLabels A)=
      (Polynomial.X : ℝ[X])^(TreeThresholdWeights.denominatorSum A).toNat*U ∧ U.eval 0 ≠ 0 :=
  exists_weighted_unit q hq A hA hAc (seedPart_card_le_three A hroot)

#print axioms rooted_channel_unit
#print axioms exists_weighted_unit
#print axioms hardPart_sumLabels_card
end Color.MultiSoftWeightedUnits
