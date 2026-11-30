import GluonHardness.MultiSoftLeadingPowers
import GluonHardness.RealDirectionGeneric

/-! Every actual nontrivial channel has a monomial times a nonzero polynomial unit. -/
noncomputable section
namespace Color.MultiSoftChannelUnits
open FourGluonSeed MultiSoftPolynomial MultiSoftLeadingPowers Polynomial

structure DirectionSeparation {m : ℕ} (q : Fin m → R4) : Prop where
  null : ∀ i, dot (q i) (q i)=0
  pair : ∀ i j, i ≠ j → dot (q i) (q j) ≠ 0
  hard : ∀ h i, dot (momentum h) (q i) ≠ 0

theorem parts_card {m : ℕ} (A : Finset (Fin 4 ⊕ Fin m)) :
    A.card=(hardPart A).card+(softPart A).card := by
  have hh := Finset.card_union_of_disjoint (parts_disjoint (hardPart A) (softPart A))
  rw [parts_union] at hh
  simpa only [hardSet,softSet,Finset.card_map] using hh

theorem hardPart_compl {m : ℕ} (A : Finset (Fin 4 ⊕ Fin m)) : hardPart Aᶜ=(hardPart A)ᶜ := by
  ext i
  simp [hardPart]

theorem first_two {m : ℕ} (I : Finset (Fin m)) (hI : 2 ≤ I.card) :
    ∃ a b, a ∈ I ∧ b ∈ I.erase a ∧ a < b ∧ ∀ i ∈ I.erase a, b ≤ i := by
  have hn : I.Nonempty := Finset.card_pos.mp (by omega)
  let a := I.min' hn
  have ha : a ∈ I := Finset.min'_mem I hn
  have he : (I.erase a).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem ha]
    omega
  let b := (I.erase a).min' he
  have hb : b ∈ I.erase a := Finset.min'_mem _ _
  refine ⟨a,b,ha,hb,?_,?_⟩
  · have hba : a ≤ b := Finset.min'_le I b (Finset.mem_erase.mp hb).2
    have hne : b ≠ a := (Finset.mem_erase.mp hb).1
    omega
  · exact fun i hi => Finset.min'_le _ _ hi

theorem hard_pair_sum_nonzero (J : Finset (Fin 4)) (hJ : J.card=2) :
    dot (∑ i ∈ J, momentum i) (∑ i ∈ J, momentum i) ≠ 0 := by
  obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp hJ
  simpa [Finset.sum_pair hab] using RealDirectionGeneric.hard_pair_nonzero a b hab

/-- All channel classes with at most two seed hard legs. -/
theorem low_hard_unit {m : ℕ} (q : Fin m → R4) (hq : DirectionSeparation q)
    (A : Finset (Fin 4 ⊕ Fin m)) (hA : 2 ≤ A.card) (hh : (hardPart A).card ≤ 2) :
    ∃ d : ℕ, ∃ U : ℝ[X], channelNumerator q A=(Polynomial.X : ℝ[X])^d*U ∧ U.eval 0 ≠ 0 := by
  have hc := parts_card A
  by_cases hz : (hardPart A).card=0
  · have he : hardPart A=∅ := Finset.card_eq_zero.mp hz
    obtain ⟨a,b,ha,hb,hab,hmin⟩ := first_two (softPart A) (by omega)
    refine ⟨a.val+b.val+2,pureUnit q (softPart A) a b,?_,?_⟩
    · rw [channel_pure_of_parts q A he]
      exact pure_channel_factor q (softPart A) a b ha hab hmin (hq.null a)
    · rw [pureUnit_zero q (softPart A) a b hab hb hmin]
      exact mul_ne_zero (by norm_num) (hq.pair a b (by omega))
  · by_cases ho : (hardPart A).card=1
    · obtain ⟨h,he⟩ := Finset.card_eq_one.mp ho
      have hn : (softPart A).Nonempty := Finset.card_pos.mp (by omega)
      let a := (softPart A).min' hn
      have ha : a ∈ softPart A := Finset.min'_mem _ _
      have hm : ∀ i ∈ softPart A, a ≤ i := fun i hi => Finset.min'_le _ _ hi
      refine ⟨a.val+1,oneUnit q (softPart A) h a,?_,?_⟩
      · rw [channel_one_of_parts q A h he]
        exact one_channel_factor q (softPart A) h a hm
      · rw [oneUnit_zero q (softPart A) h a ha hm]
        exact mul_ne_zero (by norm_num) (hq.hard h a)
    · refine ⟨0,channelNumerator q A,by simp,?_⟩
      exact mixed_channel_unit q A (hard_pair_sum_nonzero _ (by omega))

/-- All nontrivial channels, including their three/four-hard complementary classes. -/
theorem exists_channel_unit {m : ℕ} (q : Fin m → R4) (hq : DirectionSeparation q)
    (A : Finset (Fin 4 ⊕ Fin m)) (hA : 2 ≤ A.card) (hAc : 2 ≤ Aᶜ.card) :
    ∃ d : ℕ, ∃ U : ℝ[X], channelNumerator q A=(Polynomial.X : ℝ[X])^d*U ∧ U.eval 0 ≠ 0 := by
  by_cases hh : (hardPart A).card ≤ 2
  · exact low_hard_unit q hq A hA hh
  · have hc : (hardPart Aᶜ).card ≤ 2 := by
      rw [hardPart_compl,Finset.card_compl,Fintype.card_fin]
      omega
    obtain ⟨d,U,he,hn⟩ := low_hard_unit q hq Aᶜ hAc hc
    exact ⟨d,U,by rwa [channel_complement] at he,hn⟩

#print axioms first_two
#print axioms low_hard_unit
#print axioms exists_channel_unit
end Color.MultiSoftChannelUnits
