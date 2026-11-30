import GluonHardness.TreeWeightedSoftBudget
import GluonHardness.RealDirectionGeneric

/-! Exact threshold sums for channel valuations on the diagonal energy hierarchy. -/
noncomputable section
namespace Color.TreeThresholdWeights
open TreeSoftPowerBudget RealDirectionGeneric
open scoped BigOperators

def seedPart {m : ℕ} (A : Finset (Fin (4+m))) := A.filter (fun i => i.val < 4)
def softPart {m : ℕ} (A : Finset (Fin (4+m))) : Finset (Fin m) :=
  Finset.univ.filter (fun i => softLabel m i ∈ A)
def initialSoft {m : ℕ} (I : Finset (Fin m)) (j : Fin m) := I.filter (fun i => i < j)

def softEmbedding (m : ℕ) : Fin m ↪ Fin (4+m) :=
  ⟨softLabel m,fun _ _ h => Sum.inr.inj (finSumFinEquiv.injective h)⟩

@[simp] theorem softEmbedding_apply (m : ℕ) (i : Fin m) : softEmbedding m i = softLabel m i := rfl

theorem threshold_decomposition {m : ℕ} (A : Finset (Fin (4+m))) (j : Fin m) :
    A ∩ TreeWeightedSoftBudget.hardSet j =
      seedPart A ∪ (initialSoft (softPart A) j).map (softEmbedding m) := by
  ext x
  have he := finSumFinEquiv.apply_symm_apply x
  cases hx : finSumFinEquiv.symm x with
  | inl a =>
    rw [hx] at he
    rw [← he]
    have hlt : Fin.castAdd m a < (⟨4+j.val,by omega⟩ : Fin (4+m)) := by
      change a.val < 4+j.val
      omega
    have hne : ∀ b : Fin m, Fin.natAdd 4 b ≠ Fin.castAdd m a := by
      intro b hb
      have hv := congrArg Fin.val hb
      change 4+b.val=a.val at hv
      omega
    simp [TreeWeightedSoftBudget.hardSet,seedPart,initialSoft,softPart,softEmbedding_apply,softLabel,hlt,hne]
  | inr a =>
    rw [hx] at he
    rw [← he]
    have hlt : Fin.natAdd 4 a < (⟨4+j.val,by omega⟩ : Fin (4+m)) ↔ a < j := by
      change 4+a.val < 4+j.val ↔ a.val < j.val
      omega
    simp [TreeWeightedSoftBudget.hardSet,seedPart,initialSoft,softPart,softEmbedding_apply,softLabel,hlt]
    intro _
    exact ⟨fun ha => Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩,
      fun ha => (Finset.mem_filter.mp ha).2⟩

theorem threshold_card {m : ℕ} (A : Finset (Fin (4+m))) (j : Fin m) :
    (A ∩ TreeWeightedSoftBudget.hardSet j).card = (seedPart A).card+(initialSoft (softPart A) j).card := by
  rw [threshold_decomposition,Finset.card_union_of_disjoint,Finset.card_map]
  rw [Finset.disjoint_left]
  intro x hx hy
  obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hy
  have hh := (Finset.mem_filter.mp hx).2
  simp [softEmbedding_apply,softLabel] at hh

theorem initialSoft_card_le {m : ℕ} (I : Finset (Fin m)) (j : Fin m) : (initialSoft I j).card ≤ j.val := by
  have hs : initialSoft I j ⊆ Finset.Iio j := by
    intro i hi
    exact Finset.mem_Iio.mpr (Finset.mem_filter.mp hi).2
  simpa using Finset.card_le_card hs

theorem initialSoft_empty_iff {m : ℕ} (I : Finset (Fin m)) (a j : Fin m)
    (ha : a ∈ I) (hmin : ∀ i ∈ I, a ≤ i) : (initialSoft I j).card=0 ↔ j ≤ a := by
  rw [Finset.card_eq_zero]
  constructor
  · intro he
    by_contra hn
    have ham : a ∈ initialSoft I j := Finset.mem_filter.mpr ⟨ha,lt_of_not_ge hn⟩
    rw [he] at ham
    exact Finset.notMem_empty a ham
  · intro hj
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨hi,hij⟩ := Finset.mem_filter.mp hi
    exact (not_lt_of_ge ((hmin i hi).trans' hj)) hij

theorem sum_initial_indicator {m : ℕ} (a : Fin m) :
    (∑ j : Fin m, if j ≤ a then (1 : ℤ) else 0) = a.val+1 := by
  rw [← Finset.sum_filter]
  have he : Finset.univ.filter (fun j : Fin m => j ≤ a) = Finset.Iic a := by ext j; simp
  rw [he]
  simp [Fin.card_Iic]

theorem initialSoft_singleton {m : ℕ} (I : Finset (Fin m)) (a b j : Fin m)
    (ha : a ∈ I) (hb : ∀ i ∈ I.erase a, b ≤ i) (haj : a < j) (hjb : j ≤ b) :
    initialSoft I j = {a} := by
  ext i
  simp only [initialSoft,Finset.mem_filter,Finset.mem_singleton]
  constructor
  · rintro ⟨hi,hij⟩
    by_contra hia
    have hbi := hb i (Finset.mem_erase.mpr ⟨hia,hi⟩)
    exact (not_lt_of_ge (hjb.trans hbi)) hij
  · rintro rfl
    exact ⟨ha,haj⟩

theorem pure_weight_pointwise {m : ℕ} (I : Finset (Fin m)) (a b j : Fin m)
    (ha : a ∈ I) (hab : a < b) (hbI : b ∈ I.erase a)
    (hb : ∀ i ∈ I.erase a, b ≤ i) :
    denominatorWeight (3+j.val) (initialSoft I j).card =
      (if j ≤ a then 1 else 0)+(if j ≤ b then 1 else 0) := by
  have hmin : ∀ i ∈ I, a ≤ i := by
    intro i hi
    by_cases hia : i=a
    · exact hia.ge
    · exact hab.le.trans (hb i (Finset.mem_erase.mpr ⟨hia,hi⟩))
  have hle := initialSoft_card_le I j
  by_cases hja : j ≤ a
  · have hz := (initialSoft_empty_iff I a j ha hmin).mpr hja
    simp [hz,denominatorWeight,hja,hja.trans hab.le]
  · by_cases hjb : j ≤ b
    · have he := initialSoft_singleton I a b j ha hb (lt_of_not_ge hja) hjb
      simp [he,denominatorWeight,hja,hjb]
    · have htwo : 2 ≤ (initialSoft I j).card := by
        have haj : a < j := lt_of_not_ge hja
        have hbj : b < j := lt_of_not_ge hjb
        have hh : 1 < (initialSoft I j).card := Finset.one_lt_card.mpr
          ⟨a,Finset.mem_filter.mpr ⟨ha,haj⟩,b,
            Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp hbI).2,hbj⟩,ne_of_lt hab⟩
        omega
      simp [denominatorWeight,hja,hjb,show (initialSoft I j).card ≠ 0 by omega,
        show (initialSoft I j).card ≠ 1 by omega,
        show (initialSoft I j).card ≠ 3+j.val by omega]

theorem pure_weight_sum {m : ℕ} (I : Finset (Fin m)) (a b : Fin m)
    (ha : a ∈ I) (hab : a < b) (hbI : b ∈ I.erase a)
    (hb : ∀ i ∈ I.erase a, b ≤ i) :
    (∑ j : Fin m, denominatorWeight (3+j.val) (initialSoft I j).card) =
      (a.val : ℤ)+b.val+2 := by
  simp_rw [pure_weight_pointwise I a b _ ha hab hbI hb]
  rw [Finset.sum_add_distrib,sum_initial_indicator,sum_initial_indicator]
  ring

theorem one_weight_pointwise {m : ℕ} (I : Finset (Fin m)) (a j : Fin m)
    (ha : a ∈ I) (hmin : ∀ i ∈ I, a ≤ i) :
    denominatorWeight (3+j.val) (1+(initialSoft I j).card) = if j ≤ a then 1 else 0 := by
  have hle := initialSoft_card_le I j
  have hz := initialSoft_empty_iff I a j ha hmin
  by_cases hja : j ≤ a
  · simp [denominatorWeight,hz.mpr hja,hja]
  · have hn : (initialSoft I j).card ≠ 0 := fun h => hja (hz.mp h)
    rw [if_neg hja]
    unfold denominatorWeight
    split_ifs <;> omega

theorem one_weight_sum {m : ℕ} (I : Finset (Fin m)) (a : Fin m)
    (ha : a ∈ I) (hmin : ∀ i ∈ I, a ≤ i) :
    (∑ j : Fin m, denominatorWeight (3+j.val) (1+(initialSoft I j).card)) = a.val+1 := by
  simp_rw [one_weight_pointwise I a _ ha hmin]
  exact sum_initial_indicator a

theorem two_weight_pointwise {m : ℕ} (I : Finset (Fin m)) (j : Fin m) :
    denominatorWeight (3+j.val) (2+(initialSoft I j).card) = 0 := by
  have hle := initialSoft_card_le I j
  simp [denominatorWeight,show 2+(initialSoft I j).card ≠ 1 by omega,
    show 2+(initialSoft I j).card ≠ 3+j.val by omega]

theorem initialSoft_compl_card {m : ℕ} (I : Finset (Fin m)) (j : Fin m) :
    (initialSoft Iᶜ j).card+(initialSoft I j).card = j.val := by
  have hs : initialSoft I j ⊆ Finset.Iio j := by
    intro i hi
    exact Finset.mem_Iio.mpr (Finset.mem_filter.mp hi).2
  have he : initialSoft Iᶜ j = Finset.Iio j \ initialSoft I j := by
    ext i
    simp only [initialSoft,Finset.mem_filter,Finset.mem_compl,Finset.mem_sdiff,Finset.mem_Iio]
    tauto
  rw [he]
  simpa using Finset.card_sdiff_add_card_eq_card hs

theorem three_weight_pointwise {m : ℕ} (I : Finset (Fin m)) (a j : Fin m)
    (ha : a ∈ Iᶜ) (hmin : ∀ i ∈ Iᶜ, a ≤ i) :
    denominatorWeight (3+j.val) (3+(initialSoft I j).card) = if j ≤ a then 1 else 0 := by
  have hc := initialSoft_compl_card I j
  have hz := initialSoft_empty_iff Iᶜ a j ha hmin
  by_cases hja : j ≤ a
  · have hh : (initialSoft I j).card=j.val := by have := hz.mpr hja; omega
    simp [denominatorWeight,hh,hja]
  · have hh : (initialSoft I j).card ≠ j.val := by intro hh; apply hja; apply hz.mp; omega
    rw [if_neg hja]
    unfold denominatorWeight
    split_ifs <;> omega

theorem three_weight_sum {m : ℕ} (I : Finset (Fin m)) (a : Fin m)
    (ha : a ∈ Iᶜ) (hmin : ∀ i ∈ Iᶜ, a ≤ i) :
    (∑ j : Fin m, denominatorWeight (3+j.val) (3+(initialSoft I j).card)) = a.val+1 := by
  simp_rw [three_weight_pointwise I a _ ha hmin]
  exact sum_initial_indicator a

def denominatorSum {m : ℕ} (A : Finset (Fin (4+m))) : ℤ :=
  ∑ j : Fin m, denominatorWeight (3+j.val) (A ∩ TreeWeightedSoftBudget.hardSet j).card

def cubicSum {m : ℕ} (A : Finset (Fin (4+m))) : ℤ :=
  ∑ j : Fin m, if (A ∩ TreeWeightedSoftBudget.hardSet j).card=0 then 1 else 0

theorem pure_denominatorSum {m : ℕ} (A : Finset (Fin (4+m))) (a b : Fin m)
    (hA : (seedPart A).card=0) (ha : a ∈ softPart A) (hab : a < b)
    (hbI : b ∈ (softPart A).erase a) (hb : ∀ i ∈ (softPart A).erase a, b ≤ i) :
    denominatorSum A = (a.val : ℤ)+b.val+2 := by
  unfold denominatorSum
  simp_rw [threshold_card,hA,zero_add]
  exact pure_weight_sum _ a b ha hab hbI hb

theorem one_denominatorSum {m : ℕ} (A : Finset (Fin (4+m))) (a : Fin m)
    (hA : (seedPart A).card=1) (ha : a ∈ softPart A) (hmin : ∀ i ∈ softPart A, a ≤ i) :
    denominatorSum A = a.val+1 := by
  unfold denominatorSum
  simp_rw [threshold_card,hA]
  exact one_weight_sum _ a ha hmin

theorem two_denominatorSum {m : ℕ} (A : Finset (Fin (4+m))) (hA : (seedPart A).card=2) :
    denominatorSum A = 0 := by
  simp only [denominatorSum,threshold_card,hA,two_weight_pointwise,Finset.sum_const_zero]

theorem three_denominatorSum {m : ℕ} (A : Finset (Fin (4+m))) (a : Fin m)
    (hA : (seedPart A).card=3) (ha : a ∈ (softPart A)ᶜ)
    (hmin : ∀ i ∈ (softPart A)ᶜ, a ≤ i) : denominatorSum A = a.val+1 := by
  unfold denominatorSum
  simp_rw [threshold_card,hA]
  exact three_weight_sum _ a ha hmin

theorem pure_cubicSum {m : ℕ} (A : Finset (Fin (4+m))) (a : Fin m)
    (hA : (seedPart A).card=0) (ha : a ∈ softPart A) (hmin : ∀ i ∈ softPart A, a ≤ i) :
    cubicSum A = a.val+1 := by
  unfold cubicSum
  simp_rw [threshold_card,hA,zero_add,initialSoft_empty_iff _ a _ ha hmin]
  exact sum_initial_indicator a

theorem hard_cubicSum {m : ℕ} (A : Finset (Fin (4+m))) (hA : 0 < (seedPart A).card) :
    cubicSum A = 0 := by
  unfold cubicSum
  apply Finset.sum_eq_zero
  intro j _
  rw [threshold_card,if_neg (by omega)]

theorem softPart_compl {m : ℕ} (A : Finset (Fin (4+m))) : softPart Aᶜ=(softPart A)ᶜ := by
  ext i
  simp [softPart]

#print axioms pure_denominatorSum
#print axioms one_denominatorSum
#print axioms two_denominatorSum
#print axioms three_denominatorSum
#print axioms pure_cubicSum
#print axioms hard_cubicSum
#print axioms threshold_card
#print axioms initialSoft_empty_iff
end Color.TreeThresholdWeights
