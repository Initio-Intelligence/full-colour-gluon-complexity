import GluonHardness.MultiSoftJointUnits
import GluonHardness.TreeJointRegularization

/-! Actual cubic subtree momenta have the common joint soft monomial. -/
noncomputable section
namespace Color.MultiSoftJointMomentum
open FourGluonSeed TreeAmplitudeModel TreePartitions TreeSoftPowerBudget
open TreeThresholdWeights MultiSoftWeightedUnits MultiSoftJointUnits
open MultiSoftJointChannels TreeJointRegularization JointSoftRegularization Filter Topology

def actualMomenta {m : ℕ} (q : Fin m → R4) (t : Ratios m) : Fin (4+m) → R4 :=
  MultiSoftRecoil.fullMomenta q (MultiSoftRecoil.ratioEnergy t)

theorem actualMomenta_continuousAt {m : ℕ} (q : Fin m → R4) : ContinuousAt (actualMomenta q) 0 := by
  apply continuousAt_pi.mpr
  intro i
  exact continuousAt_pi.mp (jointMomenta_continuousAt q) (finSumFinEquiv.symm i)

theorem subset_sum_labels {m : ℕ} (q : Fin m → R4) (A : Finset (Fin (4+m))) (t : Ratios m) :
    (∑ i ∈ A, actualMomenta q t i) = ∑ i ∈ sumLabels A, jointMomenta q t i := by
  simp only [sumLabels,Finset.sum_map,Equiv.toEmbedding_apply]
  rfl

theorem softPart_mono {m : ℕ} {A B : Finset (Fin (4+m))} (h : A ⊆ B) : softPart A ⊆ softPart B := by
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,h (Finset.mem_filter.mp hi).2⟩

theorem seedPart_mono {m : ℕ} {A B : Finset (Fin (4+m))} (h : A ⊆ B) : seedPart A ⊆ seedPart B := by
  intro i hi
  exact Finset.mem_filter.mpr ⟨h (Finset.mem_filter.mp hi).1,(Finset.mem_filter.mp hi).2⟩

theorem subset_pure_sum {m : ℕ} (q : Fin m → R4) (A : Finset (Fin (4+m)))
    (hA : (seedPart A).card=0) (t : Ratios m) :
    (∑ i ∈ A, actualMomenta q t i)=softSum q (softPart A) t := by
  rw [subset_sum_labels,pure_labels A hA]
  simp only [MultiSoftLeadingPowers.softSet,Finset.sum_map]
  rfl

theorem subset_sum_continuousAt {m : ℕ} (q : Fin m → R4) (A : Finset (Fin (4+m))) :
    ContinuousAt (fun t => ∑ i ∈ A, actualMomenta q t i) 0 :=
  MultiSoftJointChannels.continuousAt_sum A _ 0 (fun i _ => continuousAt_pi.mp (actualMomenta_continuousAt q) i)

theorem pure_cubic_monomial {m : ℕ} (S : Finset (Fin (4+m))) (T U : TreeAmplitudeModel.Tree (4+m))
    (hT : TreeAmplitudeModel.Tree.cubic T U ∈ diagrams S) (a : Fin m) (hS : (seedPart S).card=0)
    (ha : a ∈ softPart S) (hm : ∀ i ∈ softPart S, a ≤ i) (t : Ratios m) :
    monomial (cubicExponent TreeWeightedSoftBudget.hardSet (.cubic T U)) t=
      MultiSoftRecoil.ratioEnergy t a := by
  have he : cubicExponent TreeWeightedSoftBudget.hardSet (.cubic T U) =
      (fun j : Fin m => if j ≤ a then (1 : ℤ) else 0) := by
    funext j
    rw [cubicExponent,diagram_hardCount _ S (⟨.cubic T U,hT⟩ : Diagram S),threshold_card,hS,zero_add]
    simp only [initialSoft_empty_iff _ a _ ha hm]
  rw [he]
  have hp (j : Fin m) : (t j) ^ (if j ≤ a then (1 : ℤ) else 0) =
      (t j) ^ (if j ≤ a then (1 : ℕ) else 0) := by split_ifs <;> simp
  simp_rw [monomial,hp]
  exact initial_monomial t a

theorem hard_cubic_exponent {m : ℕ} (S : Finset (Fin (4+m))) (T U : TreeAmplitudeModel.Tree (4+m))
    (hT : TreeAmplitudeModel.Tree.cubic T U ∈ diagrams S) (hS : 0 < (seedPart S).card) :
    cubicExponent TreeWeightedSoftBudget.hardSet (.cubic T U)=0 := by
  funext j
  rw [cubicExponent,diagram_hardCount _ S (⟨.cubic T U,hT⟩ : Diagram S),threshold_card]
  exact if_neg (by omega)

theorem cubic_momentumFactor {m : ℕ} (q : Fin m → R4) (S : Finset (Fin (4+m)))
    (T U : TreeAmplitudeModel.Tree (4+m)) (hT : TreeAmplitudeModel.Tree.cubic T U ∈ diagrams S) :
    Nonempty (MomentumFactor (actualMomenta q) T U
      (cubicExponent TreeWeightedSoftBudget.hardSet (.cubic T U))) := by
  have hch := cubic_children S T U hT
  have hsubT : T.leaves.toFinset ⊆ S := by
    rw [← hch.2.2.2.1]
    exact Finset.subset_union_left
  have hsubU : U.leaves.toFinset ⊆ S := by
    rw [← hch.2.2.2.1]
    exact Finset.subset_union_right
  have hmT (t : Ratios m) : T.momentum (actualMomenta q t) =
      ∑ i ∈ T.leaves.toFinset,actualMomenta q t i := diagram_momentum _ (⟨T,hch.1⟩ : Diagram _)
  have hmU (t : Ratios m) : U.momentum (actualMomenta q t) =
      ∑ i ∈ U.leaves.toFinset,actualMomenta q t i := diagram_momentum _ (⟨U,hch.2.1⟩ : Diagram _)
  by_cases hz : (seedPart S).card=0
  · have hc := MultiSoftChannelUnits.parts_card (sumLabels S)
    rw [sumLabels_card,hardPart_sumLabels_card,softPart_sumLabels,hz,zero_add] at hc
    have hnS : S.Nonempty := (tree_leafset_nonempty T).mono hsubT
    have hn : (softPart S).Nonempty := Finset.card_pos.mp (by rw [← hc]; exact Finset.card_pos.mpr hnS)
    let a := (softPart S).min' hn
    have ha : a ∈ softPart S := Finset.min'_mem _ _
    have hmin : ∀ i ∈ softPart S, a ≤ i := fun i hi => Finset.min'_le _ _ hi
    have hzeroT : (seedPart T.leaves.toFinset).card=0 := by
      have hc := Finset.card_le_card (seedPart_mono hsubT)
      omega
    have hzeroU : (seedPart U.leaves.toFinset).card=0 := by
      have hc := Finset.card_le_card (seedPart_mono hsubU)
      omega
    have hminT : ∀ i ∈ softPart T.leaves.toFinset, a ≤ i := fun i hi => hmin i (softPart_mono hsubT hi)
    have hminU : ∀ i ∈ softPart U.leaves.toFinset, a ≤ i := fun i hi => hmin i (softPart_mono hsubU hi)
    refine ⟨⟨softTail q (softPart T.leaves.toFinset) a,softTail q (softPart U.leaves.toFinset) a,
      (softTail_continuous _ _ _).continuousAt,(softTail_continuous _ _ _).continuousAt,?_,?_⟩⟩
    · exact Filter.Eventually.of_forall (fun t => by
        rw [hmT,pure_cubic_monomial S T U hT a hz ha hmin,
          subset_pure_sum q _ hzeroT,softSum_factor q _ a hminT])
    · exact Filter.Eventually.of_forall (fun t => by
        rw [hmU,pure_cubic_monomial S T U hT a hz ha hmin,
          subset_pure_sum q _ hzeroU,softSum_factor q _ a hminU])
  · have he := hard_cubic_exponent S T U hT (Nat.pos_of_ne_zero hz)
    refine ⟨⟨fun t => ∑ i ∈ T.leaves.toFinset,actualMomenta q t i,
      fun t => ∑ i ∈ U.leaves.toFinset,actualMomenta q t i,
      subset_sum_continuousAt q _,subset_sum_continuousAt q _,?_,?_⟩⟩
    · exact Filter.Eventually.of_forall (fun t => by rw [he,monomial_zero,one_smul,hmT])
    · exact Filter.Eventually.of_forall (fun t => by rw [he,monomial_zero,one_smul,hmU])

#print axioms cubic_momentumFactor
#print axioms pure_cubic_monomial
end Color.MultiSoftJointMomentum
