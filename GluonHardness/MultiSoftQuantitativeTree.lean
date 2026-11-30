import GluonHardness.TreeQuantitativeExpression
import GluonHardness.TreeQuantitativeControl
import GluonHardness.MultiSoftWeightedUnits
import GluonHardness.MultiSoftMomentumControl
import GluonHardness.MultiSoftNormalizedPropagator

/-! Actual polynomial propagators and divided momenta realize canonical tree expressions. -/
noncomputable section
namespace Color.MultiSoftQuantitativeTree
open FourGluonSeed TreeAmplitudeModel TreePartitions Polynomial
open TreeThresholdWeights MultiSoftWeightedUnits MultiSoftChannelUnits
open MultiSoftJointChannels MultiSoftJointMomentum TreeQuantitativeExpression
open NormalizedTreeBounds MultiSoftPolynomial
open scoped BigOperators
variable {m : ℕ}

abbrev ProperChannel (A : Finset (Fin (4+m))) : Prop :=
  2 ≤ A.card ∧ 2 ≤ Aᶜ.card ∧ (0 : Fin (4+m)) ∉ A

def channelUnit (q : Fin m → R4) (hq : DirectionSeparation q)
    (A : Finset (Fin (4+m))) : ℝ[X] :=
  if h : ProperChannel A then Classical.choose (rooted_channel_unit q hq A h.1 h.2.1 h.2.2) else 1

theorem channelUnit_spec (q : Fin m → R4) (hq : DirectionSeparation q)
    (A : Finset (Fin (4+m))) (h : ProperChannel A) :
    channelNumerator q (sumLabels A)=Polynomial.X^(denominatorSum A).toNat*channelUnit q hq A ∧
      (channelUnit q hq A).eval 0 ≠ 0 := by
  rw [channelUnit,dif_pos h]
  exact Classical.choose_spec (rooted_channel_unit q hq A h.1 h.2.1 h.2.2)

def diagonalMomenta (q : Fin m → R4) (t : ℝ) : Fin (4+m) → R4 :=
  MultiSoftJointMomentum.actualMomenta q (fun _ => t)

def dividedMomentum (q : Fin m → R4) (A B : Finset (Fin (4+m))) (t : ℝ) : R4 :=
  if h : (seedPart A).card=0 ∧ (softPart A).Nonempty then
    softTail q (softPart B) ((softPart A).min' h.2) (fun _ => t)
  else ∑ i ∈ B, diagonalMomenta q t i

def factors (q : Fin m → R4) (hq : DirectionSeparation q) : Factors (4+m) where
  pole T := denominatorSum T.leaves.toFinset
  cubicPower T U := cubicSum (TreeAmplitudeModel.Tree.cubic T U).leaves.toFinset
  propagator T t := ((recoilPoly q).eval t)^2*((channelUnit q hq T.leaves.toFinset).eval t)⁻¹
  leftMomentum T U := dividedMomentum q (TreeAmplitudeModel.Tree.cubic T U).leaves.toFinset T.leaves.toFinset
  rightMomentum T U := dividedMomentum q (TreeAmplitudeModel.Tree.cubic T U).leaves.toFinset U.leaves.toFinset

theorem denominatorSum_nonneg (A : Finset (Fin (4+m))) : 0 ≤ denominatorSum A := by
  apply Finset.sum_nonneg
  intro j _
  unfold TreeSoftPowerBudget.denominatorWeight
  split_ifs <;> norm_num

theorem diagonal_subset_sum (q : Fin m → R4) (A : Finset (Fin (4+m))) (t : ℝ) :
    (∑ i ∈ A, diagonalMomenta q t i)=
      ∑ i ∈ sumLabels A, MultiSoftRecoil.momenta q (diagonalEnergy t) i := by
  rw [show diagonalEnergy t=MultiSoftRecoil.ratioEnergy (fun _ : Fin m => t) from diagonalEnergy_ratio t]
  exact subset_sum_labels q A _

theorem propagator_identity (q : Fin m → R4) (hq : DirectionSeparation q)
    (A : Finset (Fin (4+m))) (hA : ProperChannel A) (t : ℝ) (ht : t ≠ 0)
    (hR : (recoilPoly q).eval t ≠ 0) (hU : (channelUnit q hq A).eval t ≠ 0) :
    (dot (∑ i ∈ A, diagonalMomenta q t i) (∑ i ∈ A, diagonalMomenta q t i))⁻¹ =
      t^(-denominatorSum A)*(((recoilPoly q).eval t)^2*((channelUnit q hq A).eval t)⁻¹) := by
  have hi := MultiSoftNormalizedPropagator.normalized_inverse q (sumLabels A)
    (channelUnit q hq A) (denominatorSum A).toNat (channelUnit_spec q hq A hA).1 t ht hR hU
  rw [← diagonal_subset_sum] at hi
  have hd : ((denominatorSum A).toNat : ℤ)=denominatorSum A :=
    Int.toNat_of_nonneg (denominatorSum_nonneg A)
  rw [← zpow_natCast,hd] at hi
  rw [← hi,zpow_neg]
  rw [← mul_assoc,inv_mul_cancel₀ (zpow_ne_zero _ ht),one_mul]

theorem dividedMomentum_identity (q : Fin m → R4) (A B : Finset (Fin (4+m)))
    (hA : A.Nonempty) (hBA : B ⊆ A) (t : ℝ) :
    (∑ i ∈ B, diagonalMomenta q t i)=t^(cubicSum A) • dividedMomentum q A B t := by
  by_cases hz : (seedPart A).card=0
  · have hc := MultiSoftChannelUnits.parts_card (sumLabels A)
    rw [sumLabels_card,hardPart_sumLabels_card,softPart_sumLabels,hz,zero_add] at hc
    have hn : (softPart A).Nonempty := Finset.card_pos.mp (by rw [← hc]; exact Finset.card_pos.mpr hA)
    let a := (softPart A).min' hn
    have ha : a ∈ softPart A := Finset.min'_mem _ _
    have hm : ∀ i ∈ softPart A, a ≤ i := fun i hi => Finset.min'_le _ _ hi
    have hB : (seedPart B).card=0 := by
      have hh := Finset.card_le_card (seedPart_mono hBA)
      omega
    have hmB : ∀ i ∈ softPart B, a ≤ i := fun i hi => hm i (softPart_mono hBA hi)
    have hp : cubicSum A=((a.val+1 : ℕ) : ℤ) := by
      simpa only [Nat.cast_add,Nat.cast_one] using pure_cubicSum A a hz ha hm
    rw [dividedMomentum,dif_pos ⟨hz,hn⟩,hp,zpow_natCast]
    change (∑ i ∈ B, MultiSoftJointMomentum.actualMomenta q (fun _ => t) i)=_
    rw [subset_pure_sum q B hB,softSum_factor q (softPart B) a hmB,
      MultiSoftRecoil.ratioEnergy_diagonal]
  · rw [hard_cubicSum A (Nat.pos_of_ne_zero hz)]
    simp only [dividedMomentum,dif_neg (show ¬((seedPart A).card=0 ∧ (softPart A).Nonempty) from fun h => hz h.1),
      zpow_zero,one_smul]

theorem cubic_momentum_identities (q : Fin m → R4) (hq : DirectionSeparation q)
    (S : Finset (Fin (4+m))) (T U : TreeAmplitudeModel.Tree (4+m))
    (hT : TreeAmplitudeModel.Tree.cubic T U ∈ diagrams S) (t : ℝ) :
    T.momentum (diagonalMomenta q t)=t^((factors q hq).cubicPower T U) • (factors q hq).leftMomentum T U t ∧
    U.momentum (diagonalMomenta q t)=t^((factors q hq).cubicPower T U) • (factors q hq).rightMomentum T U t := by
  have hch := cubic_children S T U hT
  have hs := ((mem_diagrams _ _).mp hT).2.2
  have hsubT : T.leaves.toFinset ⊆ S := by rw [← hch.2.2.2.1]; exact Finset.subset_union_left
  have hsubU : U.leaves.toFinset ⊆ S := by rw [← hch.2.2.2.1]; exact Finset.subset_union_right
  have hn : S.Nonempty := (tree_leafset_nonempty T).mono hsubT
  constructor
  · rw [diagram_momentum _ (⟨T,hch.1⟩ : Diagram _)]
    simpa only [factors,hs,subsetMomentum] using dividedMomentum_identity q S T.leaves.toFinset hn hsubT t
  · rw [diagram_momentum _ (⟨U,hch.2.1⟩ : Diagram _)]
    simpa only [factors,hs,subsetMomentum] using dividedMomentum_identity q S U.leaves.toFinset hn hsubU t

theorem diagram_valid (q : Fin m → R4) (hq : DirectionSeparation q) (t : ℝ) (ht : t ≠ 0)
    (hR : (recoilPoly q).eval t ≠ 0)
    (hUnits : ∀ A, ProperChannel A → (channelUnit q hq A).eval t ≠ 0)
    (S : Finset (Fin (4+m))) (T : TreeAmplitudeModel.Tree (4+m)) (hT : T ∈ diagrams S)
    (hsize : S.card ≤ 2+m) (hroot : (0 : Fin (4+m)) ∉ S) :
    ValidAt (factors q hq) (diagonalMomenta q t) t T := by
  induction T generalizing S with
  | leaf i => trivial
  | cubic T U ihT ihU =>
    have hch := cubic_children S T U hT
    have hsT : T.leaves.toFinset ⊆ S := by rw [← hch.2.2.2.1]; exact Finset.subset_union_left
    have hsU : U.leaves.toFinset ⊆ S := by rw [← hch.2.2.2.1]; exact Finset.subset_union_right
    have hp := cubic_momentum_identities q hq S T U hT t
    refine ⟨ihT _ hch.1 ((Finset.card_le_card hsT).trans hsize) (fun hi => hroot (hsT hi)),
      ihU _ hch.2.1 ((Finset.card_le_card hsU).trans hsize) (fun hi => hroot (hsU hi)),hp.1,hp.2,?_⟩
    have hmin : 2 ≤ S.card := by
      have hl := binary_card_lt (cubicPartition (⟨(T,U),hT⟩ : CubicCut S))
      have hn := Finset.card_pos.mpr (tree_leafset_nonempty T)
      dsimp only [cubicPartition] at hl
      omega
    have hproper : ProperChannel S := ⟨hmin,by rw [Finset.card_compl,Fintype.card_fin]; omega,hroot⟩
    have hm := diagram_momentum (diagonalMomenta q t) (⟨.cubic T U,hT⟩ : Diagram S)
    have hs := ((mem_diagrams _ _).mp hT).2.2
    simpa only [hm,factors,hs,subsetMomentum] using propagator_identity q hq S hproper t ht hR (hUnits S hproper)
  | quartic T U V ihT ihU ihV =>
    have hch := quartic_children S T U V hT
    let P := quarticPartition (⟨((T,U),V),hT⟩ : QuarticCut S)
    have hs := TreeCurrentContinuity.ternary_subsets P
    refine ⟨ihT _ hch.1 ((Finset.card_le_card hs.1).trans hsize) (fun hi => hroot (hs.1 hi)),
      ihU _ hch.2.1 ((Finset.card_le_card hs.2.1).trans hsize) (fun hi => hroot (hs.2.1 hi)),
      ihV _ hch.2.2.1 ((Finset.card_le_card hs.2.2).trans hsize) (fun hi => hroot (hs.2.2 hi)),?_⟩
    have hmin : 2 ≤ S.card := by
      have hl := ternary_card_lt P
      have hn := Finset.card_pos.mpr P.property.1
      omega
    have hproper : ProperChannel S := ⟨hmin,by rw [Finset.card_compl,Fintype.card_fin]; omega,hroot⟩
    have hm := diagram_momentum (diagonalMomenta q t) (⟨.quartic T U V,hT⟩ : Diagram S)
    have hs' := ((mem_diagrams _ _).mp hT).2.2
    simpa only [hm,factors,hs',subsetMomentum] using propagator_identity q hq S hproper t ht hR (hUnits S hproper)

theorem root_amputated_valid (q : Fin m → R4) (hq : DirectionSeparation q) (t : ℝ) (ht : t ≠ 0)
    (hR : (recoilPoly q).eval t ≠ 0)
    (hUnits : ∀ A, ProperChannel A → (channelUnit q hq A).eval t ≠ 0)
    (T : Diagram (Finset.univ.erase (0 : Fin (4+m)))) :
    AmputatedValidAt (factors q hq) (diagonalMomenta q t) t T.val := by
  have hT := T.property
  have hc : (Finset.univ.erase (0 : Fin (4+m))).card=3+m := by simp
  cases he : T.val with
  | leaf i => trivial
  | cubic U V =>
    rw [he] at hT
    have hch := cubic_children _ U V hT
    let P := cubicPartition (⟨(U,V),hT⟩ : CubicCut _)
    have hs := TreeWardInduction.binary_subsets P
    have hl := binary_card_lt P
    dsimp only [P,cubicPartition] at hl
    have hp := cubic_momentum_identities q hq _ U V hT t
    exact ⟨diagram_valid q hq t ht hR hUnits _ U hch.1 (by omega)
      (fun h0 => Finset.notMem_erase _ _ (hs.1 h0)),
      diagram_valid q hq t ht hR hUnits _ V hch.2.1 (by omega)
      (fun h0 => Finset.notMem_erase _ _ (hs.2 h0)),hp.1,hp.2⟩
  | quartic U V W =>
    rw [he] at hT
    have hch := quartic_children _ U V W hT
    let P := quarticPartition (⟨((U,V),W),hT⟩ : QuarticCut _)
    have hs := TreeCurrentContinuity.ternary_subsets P
    have hl := ternary_card_lt P
    dsimp only [P,quarticPartition] at hl
    exact ⟨diagram_valid q hq t ht hR hUnits _ U hch.1 (by omega)
      (fun h0 => Finset.notMem_erase _ _ (hs.1 h0)),
      diagram_valid q hq t ht hR hUnits _ V hch.2.1 (by omega)
      (fun h0 => Finset.notMem_erase _ _ (hs.2.1 h0)),
      diagram_valid q hq t ht hR hUnits _ W hch.2.2.1 (by omega)
      (fun h0 => Finset.notMem_erase _ _ (hs.2.2 h0))⟩

theorem cost_eq_threshold_sum (q : Fin m → R4) (hq : DirectionSeparation q)
    (S : Finset (Fin (4+m))) (T : TreeAmplitudeModel.Tree (4+m)) (hT : T ∈ diagrams S) :
    cost (factors q hq) T = ∑ j : Fin m,
      TreeSoftPowerBudget.currentPoleCost (TreeWeightedSoftBudget.hardSet j) (3+j.val) T := by
  induction T generalizing S with
  | leaf i => simp [cost,TreeSoftPowerBudget.currentPoleCost]
  | cubic T U ihT ihU =>
    have hch := cubic_children S T U hT
    have hs := ((mem_diagrams _ _).mp hT).2.2
    have hh (j : Fin m) := TreeSoftPowerBudget.diagram_hardCount
      (TreeWeightedSoftBudget.hardSet j) S (⟨.cubic T U,hT⟩ : Diagram S)
    change ∀ j, _ at hh
    simp only [TreeSoftPowerBudget.hardCount] at hh
    rw [cost,ihT _ hch.1,ihU _ hch.2.1]
    simp only [factors,hs,denominatorSum,cubicSum,TreeSoftPowerBudget.currentPoleCost,hh]
    simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib]
    ring
  | quartic T U V ihT ihU ihV =>
    have hch := quartic_children S T U V hT
    have hs := ((mem_diagrams _ _).mp hT).2.2
    have hh (j : Fin m) := TreeSoftPowerBudget.diagram_hardCount
      (TreeWeightedSoftBudget.hardSet j) S (⟨.quartic T U V,hT⟩ : Diagram S)
    change ∀ j, _ at hh
    simp only [TreeSoftPowerBudget.hardCount] at hh
    rw [cost,ihT _ hch.1,ihU _ hch.2.1,ihV _ hch.2.2.1]
    simp only [factors,hs,denominatorSum,TreeSoftPowerBudget.currentPoleCost,hh,Finset.sum_add_distrib]
    ring

theorem amputatedCost_eq_threshold_sum (q : Fin m → R4) (hq : DirectionSeparation q)
    (S : Finset (Fin (4+m))) (T : TreeAmplitudeModel.Tree (4+m)) (hT : T ∈ diagrams S) :
    amputatedCost (factors q hq) T = ∑ j : Fin m,
      TreeSoftPowerBudget.amputatedPoleCost (TreeWeightedSoftBudget.hardSet j) (3+j.val) T := by
  cases T with
  | leaf i => simp [amputatedCost,TreeSoftPowerBudget.amputatedPoleCost]
  | cubic T U =>
    have hch := cubic_children S T U hT
    have hs := ((mem_diagrams _ _).mp hT).2.2
    have hh (j : Fin m) := TreeSoftPowerBudget.diagram_hardCount
      (TreeWeightedSoftBudget.hardSet j) S (⟨.cubic T U,hT⟩ : Diagram S)
    change ∀ j, _ at hh
    simp only [TreeSoftPowerBudget.hardCount] at hh
    rw [amputatedCost,cost_eq_threshold_sum q hq _ T hch.1,cost_eq_threshold_sum q hq _ U hch.2.1]
    simp only [factors,hs,cubicSum,TreeSoftPowerBudget.amputatedPoleCost,hh,
      Finset.sum_add_distrib,Finset.sum_sub_distrib]
  | quartic T U V =>
    have hch := quartic_children S T U V hT
    rw [amputatedCost,cost_eq_threshold_sum q hq _ T hch.1,
      cost_eq_threshold_sum q hq _ U hch.2.1,cost_eq_threshold_sum q hq _ V hch.2.2.1]
    simp only [TreeSoftPowerBudget.amputatedPoleCost,Finset.sum_add_distrib]

theorem root_cost_bound (q : Fin m → R4) (hq : DirectionSeparation q)
    (T : Diagram (Finset.univ.erase (0 : Fin (4+m)))) :
    amputatedCost (factors q hq) T.val ≤ ((m : ℤ)*(m+1))/2 := by
  rw [amputatedCost_eq_threshold_sum q hq _ T.val T.property]
  exact TreeWeightedSoftBudget.diagonal_budget T

theorem recoil_nonzero (q : Fin m → R4) (A : ℝ) (hbound : ∀ i μ, |q i μ| ≤ A)
    (t : ℝ) (ht : |t| ≤ 1) (hs : MultiSoftFactorControl.recoilScale m A*|t| ≤ 2) :
    (recoilPoly q).eval t ≠ 0 := by
  have hh := (MultiSoftFactorControl.recoil_control q A hbound t ht).difference
  intro hz
  rw [hz,recoilPoly_zero] at hh
  norm_num at hh
  linarith

theorem channelUnit_nonzero (q : Fin m → R4) (hq : DirectionSeparation q) (A : ℝ) (hA : 0 ≤ A)
    (hbound : ∀ i μ, |q i μ| ≤ A) (hqi : ∀ i μ, ∃ z : ℤ, (4 : ℝ)*q i μ=(z : ℝ))
    (S : Finset (Fin (4+m))) (hS : ProperChannel S) (t : ℝ) (ht : |t| ≤ 1)
    (hs : MultiSoftUnitBounds.variationScale m A*|t| ≤ 1/512) : (channelUnit q hq S).eval t ≠ 0 := by
  have hh := MultiSoftUnitBounds.channel_unit_bounds q A hA hbound hqi (sumLabels S)
    (channelUnit q hq S) (denominatorSum S).toNat (channelUnit_spec q hq S hS).1
    (channelUnit_spec q hq S hS).2 t ht hs
  intro hz
  rw [hz,abs_zero] at hh
  norm_num at hh

theorem root_amputated_valid_small (q : Fin m → R4) (hq : DirectionSeparation q)
    (A : ℝ) (hA : 0 ≤ A) (hbound : ∀ i μ, |q i μ| ≤ A)
    (hqi : ∀ i μ, ∃ z : ℤ, (4 : ℝ)*q i μ=(z : ℝ)) (t : ℝ) (ht0 : t ≠ 0) (ht : |t| ≤ 1)
    (hR : MultiSoftFactorControl.recoilScale m A*|t| ≤ 2)
    (hU : MultiSoftUnitBounds.variationScale m A*|t| ≤ 1/512)
    (T : Diagram (Finset.univ.erase (0 : Fin (4+m)))) :
    AmputatedValidAt (factors q hq) (diagonalMomenta q t) t T.val :=
  root_amputated_valid q hq t ht0 (recoil_nonzero q A hbound t ht hR)
    (fun S hS => channelUnit_nonzero q hq A hA hbound hqi S hS t ht hU) T

theorem propagator_control (q : Fin m → R4) (hq : DirectionSeparation q)
    (A : ℝ) (hA : 0 ≤ A) (hbound : ∀ i μ, |q i μ| ≤ A)
    (hqi : ∀ i μ, ∃ z : ℤ, (4 : ℝ)*q i μ=(z : ℝ))
    (T : TreeAmplitudeModel.Tree (4+m)) (hT : ProperChannel T.leaves.toFinset)
    (t : ℝ) (ht : |t| ≤ 1) (hs : MultiSoftUnitBounds.variationScale m A*|t| ≤ 1/512) :
    ScalarControl ((factors q hq).propagator T) t (MultiSoftFactorControl.propagatorScale m A) |t| :=
  MultiSoftFactorControl.propagator_control q A hA hbound hqi (sumLabels T.leaves.toFinset)
    (channelUnit q hq T.leaves.toFinset) (denominatorSum T.leaves.toFinset).toNat
    (channelUnit_spec q hq _ hT).1 (channelUnit_spec q hq _ hT).2 t ht hs

theorem dividedMomentum_control (q : Fin m → R4) (A : ℝ) (hA : 0 ≤ A)
    (hbound : ∀ i μ, |q i μ| ≤ A) (S B : Finset (Fin (4+m))) (t K : ℝ)
    (ht : |t| ≤ 1) (hs : MultiSoftFactorControl.recoilScale m A*|t| ≤ 2)
    (hmK : (4+m)*MultiSoftFactorControl.momentumScale m A ≤ K)
    (htK : (m+1)*m*A ≤ K) : VectorControl (dividedMomentum q S B) t K |t| := by
  unfold dividedMomentum
  split_ifs with h
  · apply MultiSoftMomentumControl.vector_mono
      (MultiSoftMomentumControl.softTail_control q A hA hbound (softPart B) ((softPart S).min' h.2) t ht)
    · have hc : ((softPart B).card : ℝ) ≤ m := by exact_mod_cast (show (softPart B).card ≤ m by simpa using Finset.card_le_univ (s := softPart B))
      calc
        _ ≤ (m+1)*((m : ℝ)*A) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hc hA) (by positivity)
        _ ≤ K := by nlinarith
    · exact abs_nonneg t
  · apply MultiSoftMomentumControl.vector_mono
      (MultiSoftMomentumControl.actual_subset_control q A hA hbound B t ht hs)
    · have hc : (B.card : ℝ) ≤ 4+m := by exact_mod_cast (show B.card ≤ 4+m by simpa using Finset.card_le_univ (s := B))
      have hn : 0 ≤ MultiSoftFactorControl.momentumScale m A := by
        have hh := (MultiSoftFactorControl.momentum_control q A hA hbound t ht hs (Sum.inl 0)).value 0
        exact (abs_nonneg _).trans hh
      exact (mul_le_mul_of_nonneg_right hc hn).trans hmK
    · exact abs_nonneg t

open TreeQuantitativeControl

theorem diagram_controlled (q : Fin m → R4) (hq : DirectionSeparation q)
    (A : ℝ) (hA : 0 ≤ A) (hbound : ∀ i μ, |q i μ| ≤ A)
    (hqi : ∀ i μ, ∃ z : ℤ, (4 : ℝ)*q i μ=(z : ℝ))
    (ε : ℝ → Fin (4+m) → R4) (t K : ℝ) (ht : |t| ≤ 1)
    (hR : MultiSoftFactorControl.recoilScale m A*|t| ≤ 2)
    (hU : MultiSoftUnitBounds.variationScale m A*|t| ≤ 1/512)
    (hpK : MultiSoftFactorControl.propagatorScale m A ≤ K)
    (hmK : (4+m)*MultiSoftFactorControl.momentumScale m A ≤ K)
    (htK : (m+1)*m*A ≤ K)
    (hε : ∀ i, VectorControl (fun x => ε x i) t K |t|)
    (S : Finset (Fin (4+m))) (T : TreeAmplitudeModel.Tree (4+m)) (hT : T ∈ diagrams S)
    (hsize : S.card ≤ 2+m) (hroot : (0 : Fin (4+m)) ∉ S) :
    ControlledFactors (factors q hq) ε t K |t| T := by
  have hm := dividedMomentum_control q A hA hbound
  have hp (T : TreeAmplitudeModel.Tree (4+m)) (hP : ProperChannel T.leaves.toFinset) :=
    PolynomialFactorControl.scalar_mono (propagator_control q hq A hA hbound hqi T hP t ht hU) hpK (abs_nonneg t)
  induction T generalizing S with
  | leaf i => exact hε i
  | cubic T U ihT ihU =>
    have hch := cubic_children S T U hT
    have hsT : T.leaves.toFinset ⊆ S := by rw [← hch.2.2.2.1]; exact Finset.subset_union_left
    have hsU : U.leaves.toFinset ⊆ S := by rw [← hch.2.2.2.1]; exact Finset.subset_union_right
    have hmin : 2 ≤ S.card := by
      have hl := binary_card_lt (cubicPartition (⟨(T,U),hT⟩ : CubicCut S))
      have hn := Finset.card_pos.mpr (tree_leafset_nonempty T)
      dsimp only [cubicPartition] at hl
      omega
    have hproper : ProperChannel S := ⟨hmin,by rw [Finset.card_compl,Fintype.card_fin]; omega,hroot⟩
    have he := ((mem_diagrams _ _).mp hT).2.2
    exact ⟨hp _ (by simpa only [he] using hproper),
      hm _ _ t K ht hR hmK htK,hm _ _ t K ht hR hmK htK,
      ihT _ hch.1 ((Finset.card_le_card hsT).trans hsize) (fun hi => hroot (hsT hi)),
      ihU _ hch.2.1 ((Finset.card_le_card hsU).trans hsize) (fun hi => hroot (hsU hi))⟩
  | quartic T U V ihT ihU ihV =>
    have hch := quartic_children S T U V hT
    let P := quarticPartition (⟨((T,U),V),hT⟩ : QuarticCut S)
    have hs := TreeCurrentContinuity.ternary_subsets P
    have hmin : 2 ≤ S.card := by
      have hl := ternary_card_lt P
      have hn := Finset.card_pos.mpr P.property.1
      omega
    have hproper : ProperChannel S := ⟨hmin,by rw [Finset.card_compl,Fintype.card_fin]; omega,hroot⟩
    have he := ((mem_diagrams _ _).mp hT).2.2
    exact ⟨hp _ (by simpa only [he] using hproper),
      ihT _ hch.1 ((Finset.card_le_card hs.1).trans hsize) (fun hi => hroot (hs.1 hi)),
      ihU _ hch.2.1 ((Finset.card_le_card hs.2.1).trans hsize) (fun hi => hroot (hs.2.1 hi)),
      ihV _ hch.2.2.1 ((Finset.card_le_card hs.2.2).trans hsize) (fun hi => hroot (hs.2.2 hi))⟩

theorem root_amputated_controlled (q : Fin m → R4) (hq : DirectionSeparation q)
    (A : ℝ) (hA : 0 ≤ A) (hbound : ∀ i μ, |q i μ| ≤ A)
    (hqi : ∀ i μ, ∃ z : ℤ, (4 : ℝ)*q i μ=(z : ℝ))
    (ε : ℝ → Fin (4+m) → R4) (t K : ℝ) (ht : |t| ≤ 1)
    (hR : MultiSoftFactorControl.recoilScale m A*|t| ≤ 2)
    (hU : MultiSoftUnitBounds.variationScale m A*|t| ≤ 1/512)
    (hpK : MultiSoftFactorControl.propagatorScale m A ≤ K)
    (hmK : (4+m)*MultiSoftFactorControl.momentumScale m A ≤ K)
    (htK : (m+1)*m*A ≤ K)
    (hε : ∀ i, VectorControl (fun x => ε x i) t K |t|)
    (T : Diagram (Finset.univ.erase (0 : Fin (4+m)))) :
    AmputatedControlledFactors (factors q hq) ε t K |t| T.val := by
  have hrec := diagram_controlled q hq A hA hbound hqi ε t K ht hR hU hpK hmK htK hε
  have hm := dividedMomentum_control q A hA hbound
  have hT := T.property
  have hc : (Finset.univ.erase (0 : Fin (4+m))).card=3+m := by simp
  cases he : T.val with
  | leaf i => exact hε i
  | cubic U V =>
    rw [he] at hT
    have hch := cubic_children _ U V hT
    let P := cubicPartition (⟨(U,V),hT⟩ : CubicCut _)
    have hs := TreeWardInduction.binary_subsets P
    have hl := binary_card_lt P
    dsimp only [P,cubicPartition] at hl
    exact ⟨hm _ _ t K ht hR hmK htK,hm _ _ t K ht hR hmK htK,
      hrec _ U hch.1 (by omega) (fun h0 => Finset.notMem_erase _ _ (hs.1 h0)),
      hrec _ V hch.2.1 (by omega) (fun h0 => Finset.notMem_erase _ _ (hs.2 h0))⟩
  | quartic U V W =>
    rw [he] at hT
    have hch := quartic_children _ U V W hT
    let P := quarticPartition (⟨((U,V),W),hT⟩ : QuarticCut _)
    have hs := TreeCurrentContinuity.ternary_subsets P
    have hl := ternary_card_lt P
    dsimp only [P,quarticPartition] at hl
    exact ⟨hrec _ U hch.1 (by omega) (fun h0 => Finset.notMem_erase _ _ (hs.1 h0)),
      hrec _ V hch.2.1 (by omega) (fun h0 => Finset.notMem_erase _ _ (hs.2.1 h0)),
      hrec _ W hch.2.2.1 (by omega) (fun h0 => Finset.notMem_erase _ _ (hs.2.2 h0))⟩

theorem cubicSum_le (S : Finset (Fin (4+m))) : cubicSum S ≤ m := by
  calc
    _ ≤ ∑ _j : Fin m, (1 : ℤ) := Finset.sum_le_sum (fun j _ => by
      split_ifs <;> norm_num)
    _ = m := by simp

theorem cost_lower (q : Fin m → R4) (hq : DirectionSeparation q)
    (T : TreeAmplitudeModel.Tree (4+m)) : -(m : ℤ)*T.cubicCount ≤ cost (factors q hq) T := by
  induction T with
  | leaf i => simp [cost,Tree.cubicCount]
  | cubic T U ihT ihU =>
    have hp := denominatorSum_nonneg (TreeAmplitudeModel.Tree.cubic T U).leaves.toFinset
    have hc := cubicSum_le (TreeAmplitudeModel.Tree.cubic T U).leaves.toFinset
    simp only [cost,factors,Tree.cubicCount,Nat.cast_add,Nat.cast_one] at *
    nlinarith
  | quartic T U V ihT ihU ihV =>
    have hp := denominatorSum_nonneg (TreeAmplitudeModel.Tree.quartic T U V).leaves.toFinset
    simp only [cost,factors,Tree.cubicCount,Nat.cast_add] at *
    nlinarith

theorem amputatedCost_lower (q : Fin m → R4) (hq : DirectionSeparation q)
    (T : TreeAmplitudeModel.Tree (4+m)) : -(m : ℤ)*T.cubicCount ≤ amputatedCost (factors q hq) T := by
  cases T with
  | leaf i => simp [amputatedCost,Tree.cubicCount]
  | cubic T U =>
    have hT := cost_lower q hq T
    have hU := cost_lower q hq U
    have hc := cubicSum_le (TreeAmplitudeModel.Tree.cubic T U).leaves.toFinset
    simp only [amputatedCost,factors,Tree.cubicCount,Nat.cast_add,Nat.cast_one] at *
    nlinarith
  | quartic T U V =>
    have hT := cost_lower q hq T
    have hU := cost_lower q hq U
    have hV := cost_lower q hq V
    simp only [amputatedCost,Tree.cubicCount,Nat.cast_add]
    nlinarith

/-- A single scale for propagators, divided momenta, leaf controls of scale B,
    and the final nonnegative power. Absolute values avoid hidden sign premises. -/
def totalControl (m : ℕ) (A B : ℝ) : ℝ :=
  1+|B|+|MultiSoftFactorControl.propagatorScale m A|+
    |(4+m)*MultiSoftFactorControl.momentumScale m A|+|(m+1)*m*A|+3*(m+4)^2

theorem totalControl_bounds (m : ℕ) (A B : ℝ) :
    1 ≤ totalControl m A B ∧ B ≤ totalControl m A B ∧
    MultiSoftFactorControl.propagatorScale m A ≤ totalControl m A B ∧
    (4+m)*MultiSoftFactorControl.momentumScale m A ≤ totalControl m A B ∧
    (m+1)*m*A ≤ totalControl m A B ∧ 3*(m+4)^2+1 ≤ totalControl m A B := by
  unfold totalControl
  have hp := le_abs_self (MultiSoftFactorControl.propagatorScale m A)
  have hm := le_abs_self ((4+(m : ℝ))*MultiSoftFactorControl.momentumScale m A)
  have ht := le_abs_self (((m : ℝ)+1)*m*A)
  have hb := le_abs_self B
  have hp0 := abs_nonneg (MultiSoftFactorControl.propagatorScale m A)
  have hm0 := abs_nonneg ((4+(m : ℝ))*MultiSoftFactorControl.momentumScale m A)
  have ht0 := abs_nonneg (((m : ℝ)+1)*m*A)
  have hb0 := abs_nonneg B
  have hs := sq_nonneg ((m : ℝ)+4)
  constructor; · linarith
  constructor; · linarith
  constructor; · linarith
  constructor; · linarith
  constructor <;> linarith

theorem root_power_bound (q : Fin m → R4) (hq : DirectionSeparation q) (A B : ℝ)
    (T : Diagram (Finset.univ.erase (0 : Fin (4+m)))) :
    (((((m : ℤ)*(m+1))/2-amputatedCost (factors q hq) T.val).toNat : ℝ)+1) ≤ totalControl m A B := by
  have hT := (mem_diagrams _ _).mp T.property
  have hlen : T.val.leaves.length=3+m := by
    rw [← List.toFinset_card_of_nodup hT.2.1,hT.2.2]
    simp
  have hcount := T.val.leaves_length_eq_vertices
  have hc : (T.val.cubicCount : ℤ) ≤ (m : ℤ)+2 := by omega
  have hlo := amputatedCost_lower q hq T.val
  have hdiv : ((m : ℤ)*(m+1))/2 ≤ (m : ℤ)*(m+1) :=
    Int.ediv_le_self 2 (by positivity)
  have hlim : ((m : ℤ)*(m+1))/2-amputatedCost (factors q hq) T.val ≤ 3*((m : ℤ)+4)^2 := by
    have hm : (0 : ℤ) ≤ m := by positivity
    nlinarith
  have hnat : (((m : ℤ)*(m+1))/2-amputatedCost (factors q hq) T.val).toNat ≤ 3*(m+4)^2 := by
    apply Int.toNat_le.mpr
    exact_mod_cast hlim
  have hreal : (((((m : ℤ)*(m+1))/2-amputatedCost (factors q hq) T.val).toNat : ℝ)) ≤ 3*((m : ℝ)+4)^2 := by
    exact_mod_cast hnat
  exact (add_le_add hreal (le_refl 1)).trans (totalControl_bounds m A B).2.2.2.2.2

theorem normalized_controlled_total (q : Fin m → R4) (hq : DirectionSeparation q)
    (A B : ℝ) (hA : 0 ≤ A) (hbound : ∀ i μ, |q i μ| ≤ A)
    (hqi : ∀ i μ, ∃ z : ℤ, (4 : ℝ)*q i μ=(z : ℝ))
    (ε : ℝ → Fin (4+m) → R4) (c : Fin (4+m) → ColorIndex)
    (t : ℝ) (ht : |t| ≤ 1)
    (hR : MultiSoftFactorControl.recoilScale m A*|t| ≤ 2)
    (hU : MultiSoftUnitBounds.variationScale m A*|t| ≤ 1/512)
    (hε : ∀ i, VectorControl (fun x => ε x i) t B |t|)
    (T : Diagram (Finset.univ.erase (0 : Fin (4+m)))) :
    (normalizedExpression (factors q hq) ε c (((m : ℤ)*(m+1))/2) T.val).Controlled
      t (totalControl m A B) |t| := by
  have hh := totalControl_bounds m A B
  apply TreeQuantitativeControl.normalized_controlled _ _ _ _ _ _ hh.1 ht T.val
  · exact root_amputated_controlled q hq A hA hbound hqi ε t _ ht hR hU hh.2.2.1
      hh.2.2.2.1 hh.2.2.2.2.1
      (fun i => MultiSoftMomentumControl.vector_mono (hε i) hh.2.1 (abs_nonneg t)) T
  · exact root_power_bound q hq A B T

#print axioms normalized_controlled_total
#print axioms root_amputated_controlled
#print axioms root_amputated_valid_small
#print axioms dividedMomentum_control
#print axioms cost_eq_threshold_sum
#print axioms root_cost_bound
#print axioms root_amputated_valid
#print axioms channelUnit_spec
#print axioms propagator_identity
end Color.MultiSoftQuantitativeTree
