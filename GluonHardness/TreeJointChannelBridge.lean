import GluonHardness.TreeJointRegularization
import GluonHardness.MultiSoftJointUnits
import GluonHardness.MultiSoftJointMomentum

/-! Actual joint channel factors transported through proper tree subdiagrams. -/
noncomputable section
namespace Color.TreeJointChannelBridge
open FourGluonSeed TreeAmplitudeModel TreePartitions TreeSoftPowerBudget
open JointSoftRegularization TreeJointRegularization MultiSoftChannelUnits
open MultiSoftJointChannels MultiSoftJointUnits MultiSoftWeightedUnits Filter Topology

variable {m n : ℕ}

def subsetExponent (H : Fin m → Finset (Fin n)) (h : Fin m → ℕ) (A : Finset (Fin n)) : Exponent m :=
  fun j => denominatorWeight (h j) (A ∩ H j).card

def actualMomenta (q : Fin m → R4) (t : Parameter m) : Fin (4+m) → R4 :=
  MultiSoftRecoil.fullMomenta q (MultiSoftRecoil.ratioEnergy t)

theorem actual_channel (q : Fin m → R4) (A : Finset (Fin (4+m))) (t : Parameter m) :
    channel q (sumLabels A) t=dot (subsetMomentum (actualMomenta q t) A)
      (subsetMomentum (actualMomenta q t) A) := by
  simp only [channel,sumLabels,Finset.sum_map,actualMomenta,subsetMomentum,
    MultiSoftRecoil.fullMomenta,Function.comp_apply,jointMomenta,Equiv.toEmbedding_apply]

theorem actual_monomial (A : Finset (Fin (4+m))) (t : Parameter m) :
    channelMonomial A t=monomial (subsetExponent TreeWeightedSoftBudget.hardSet (fun j => 3+j.val) A) t := by
  apply Finset.prod_congr rfl
  intro j _
  change t j^channelPower A j=t j^(denominatorWeight (3+j.val) (A ∩ TreeWeightedSoftBudget.hardSet j).card)
  rw [← channelPower_cast A j,zpow_natCast]

/-- Actual kinematics supplies each internal denominator unit; no root unit is used. -/
def actual_unit (q : Fin m → R4) (hq : DirectionSeparation q) (A : Finset (Fin (4+m)))
    (hA : 2 ≤ A.card) (hAc : 2 ≤ Aᶜ.card) (hroot : (0 : Fin (4+m)) ∉ A) :
    UnitFactor (fun t => dot (subsetMomentum (actualMomenta q t) A) (subsetMomentum (actualMomenta q t) A))
      (subsetExponent TreeWeightedSoftBudget.hardSet (fun j => 3+j.val) A) := by
  let V := Classical.choose (rooted_joint_unit q hq A hA hAc hroot)
  have hv := Classical.choose_spec (rooted_joint_unit q hq A hA hAc hroot)
  have he := hv.2.2
  refine ⟨V,hv.1,hv.2.1,?_⟩
  filter_upwards [he.filter_mono nhdsWithin_le_nhds] with t ht
  rwa [actual_channel,actual_monomial] at ht

theorem diagram_factored_of_data (H : Fin m → Finset (Fin n)) (h : Fin m → ℕ)
    (p : Parameter m → Fin n → R4) (S : Finset (Fin n)) (T : Tree n) (hT : T ∈ diagrams S)
    (hD : ∀ A ⊆ S, 2 ≤ A.card → Nonempty (UnitFactor
      (fun t => dot (subsetMomentum (p t) A) (subsetMomentum (p t) A)) (subsetExponent H h A)))
    (hM : ∀ A ⊆ S, ∀ U V, Tree.cubic U V ∈ diagrams A →
      Nonempty (MomentumFactor p U V (cubicExponent H (.cubic U V)))) : FactoredTree H h p T := by
  induction T generalizing S with
  | leaf i => trivial
  | cubic T U ihT ihU =>
    let P := cubicPartition (⟨(T,U),hT⟩ : CubicCut S)
    have hsub := TreeWardInduction.binary_subsets P
    have hch := cubic_children S T U hT
    refine ⟨ihT _ hch.1 (fun A hA h2 => hD A (hA.trans hsub.1) h2)
        (fun A hA U V hv => hM A (hA.trans hsub.1) U V hv),
      ihU _ hch.2.1 (fun A hA h2 => hD A (hA.trans hsub.2) h2)
        (fun A hA U V hv => hM A (hA.trans hsub.2) U V hv),hM S Finset.Subset.rfl T U hT,?_⟩
    have hm := fun t => diagram_momentum (p t) (⟨Tree.cubic T U,hT⟩ : Diagram S)
    have hh := fun j => diagram_hardCount (H j) S (⟨Tree.cubic T U,hT⟩ : Diagram S)
    have hc := binary_card_lt P
    have hp := Finset.card_pos.mpr P.property.1
    have hf := hD S Finset.Subset.rfl (by omega)
    have he : channelExponent H h (.cubic T U)=subsetExponent H h S := by
      funext j
      exact congrArg (denominatorWeight (h j)) (hh j)
    rw [he]
    simpa only [hm] using hf
  | quartic T U V ihT ihU ihV =>
    let P := quarticPartition (⟨((T,U),V),hT⟩ : QuarticCut S)
    have hsub := TreeCurrentContinuity.ternary_subsets P
    have hch := quartic_children S T U V hT
    refine ⟨ihT _ hch.1 (fun A hA h2 => hD A (hA.trans hsub.1) h2)
        (fun A hA U V hv => hM A (hA.trans hsub.1) U V hv),
      ihU _ hch.2.1 (fun A hA h2 => hD A (hA.trans hsub.2.1) h2)
        (fun A hA U V hv => hM A (hA.trans hsub.2.1) U V hv),
      ihV _ hch.2.2.1 (fun A hA h2 => hD A (hA.trans hsub.2.2) h2)
        (fun A hA U V hv => hM A (hA.trans hsub.2.2) U V hv),?_⟩
    have hm := fun t => diagram_momentum (p t) (⟨Tree.quartic T U V,hT⟩ : Diagram S)
    have hh := fun j => diagram_hardCount (H j) S (⟨Tree.quartic T U V,hT⟩ : Diagram S)
    have hc := ternary_card_lt P
    have hp := Finset.card_pos.mpr P.property.1
    have hf := hD S Finset.Subset.rfl (by omega)
    have he : channelExponent H h (.quartic T U V)=subsetExponent H h S := by
      funext j
      exact congrArg (denominatorWeight (h j)) (hh j)
    rw [he]
    simpa only [hm] using hf

theorem diagram_amputated_factored_of_data (H : Fin m → Finset (Fin n)) (h : Fin m → ℕ)
    (p : Parameter m → Fin n → R4) (S : Finset (Fin n)) (T : Tree n) (hT : T ∈ diagrams S)
    (hD : ∀ A ⊆ S, 2 ≤ A.card → A.card < S.card → Nonempty (UnitFactor
      (fun t => dot (subsetMomentum (p t) A) (subsetMomentum (p t) A)) (subsetExponent H h A)))
    (hM : ∀ A ⊆ S, ∀ U V, Tree.cubic U V ∈ diagrams A →
      Nonempty (MomentumFactor p U V (cubicExponent H (.cubic U V)))) : AmputatedFactoredTree H h p T := by
  cases T with
  | leaf i => trivial
  | cubic T U =>
    let P := cubicPartition (⟨(T,U),hT⟩ : CubicCut S)
    have hsub := TreeWardInduction.binary_subsets P
    have hch := cubic_children S T U hT
    have hc := binary_card_lt P
    refine ⟨diagram_factored_of_data H h p _ T hch.1
      (fun A hA h2 => hD A (hA.trans hsub.1) h2 ((Finset.card_le_card hA).trans_lt hc.1))
      (fun A hA U V hv => hM A (hA.trans hsub.1) U V hv),
      diagram_factored_of_data H h p _ U hch.2.1
      (fun A hA h2 => hD A (hA.trans hsub.2) h2 ((Finset.card_le_card hA).trans_lt hc.2))
      (fun A hA U V hv => hM A (hA.trans hsub.2) U V hv),hM S Finset.Subset.rfl T U hT⟩
  | quartic T U V =>
    let P := quarticPartition (⟨((T,U),V),hT⟩ : QuarticCut S)
    have hsub := TreeCurrentContinuity.ternary_subsets P
    have hch := quartic_children S T U V hT
    have hc := ternary_card_lt P
    refine ⟨diagram_factored_of_data H h p _ T hch.1
      (fun A hA h2 => hD A (hA.trans hsub.1) h2 ((Finset.card_le_card hA).trans_lt hc.1))
      (fun A hA U V hv => hM A (hA.trans hsub.1) U V hv),
      diagram_factored_of_data H h p _ U hch.2.1
      (fun A hA h2 => hD A (hA.trans hsub.2.1) h2 ((Finset.card_le_card hA).trans_lt hc.2.1))
      (fun A hA U V hv => hM A (hA.trans hsub.2.1) U V hv),
      diagram_factored_of_data H h p _ V hch.2.2.1
      (fun A hA h2 => hD A (hA.trans hsub.2.2) h2 ((Finset.card_le_card hA).trans_lt hc.2.2))
      (fun A hA U V hv => hM A (hA.trans hsub.2.2) U V hv)⟩


/-- All data are now derived from the actual joint recoil and literal tree supports. -/
theorem all_diagrams_amputated_factored (q : Fin m → R4) (hq : DirectionSeparation q) :
    ∀ T : Diagram (Finset.univ.erase (0 : Fin (4+m))),
      AmputatedFactoredTree TreeWeightedSoftBudget.hardSet (fun j => 3+j.val) (actualMomenta q) T.val := by
  intro T
  apply diagram_amputated_factored_of_data _ _ _ _ T.val T.property
  · intro A hA hcard hlt
    have hs : (Finset.univ.erase (0 : Fin (4+m))).card=3+m := by simp
    have hc : 2 ≤ Aᶜ.card := by
      rw [Finset.card_compl,Fintype.card_fin]
      omega
    have hr : (0 : Fin (4+m)) ∉ A := fun h0 => Finset.notMem_erase _ _ (hA h0)
    exact ⟨actual_unit q hq A hcard hc hr⟩
  · intro A _ U V hv
    exact MultiSoftJointMomentum.cubic_momentumFactor q A U V hv

def actual_current_regularized (q : Fin m → R4) (hq : DirectionSeparation q)
    (ε : Parameter m → Fin (4+m) → R4) (c : Fin (4+m) → ColorIndex)
    (hε : ContinuousAt ε 0) :
    Regularized (fun t => amputatedCurrent (actualMomenta q t) (ε t) c
      (Finset.univ.erase (0 : Fin (4+m)))) (softAllowance m) :=
  fullRoot_current_regularized (actualMomenta q) ε c hε (all_diagrams_amputated_factored q hq)

/-- The original amplitude, with every propagator and cubic factor discharged. -/
def actual_amplitude_regularized (q : Fin m → R4) (hq : DirectionSeparation q)
    (ε : Parameter m → Fin (4+m) → R4) (c : Fin (4+m) → ColorIndex)
    (hε : ContinuousAt ε 0) :
    Regularized (fun t => amplitude (actualMomenta q t) (ε t) c 0) (softAllowance m) :=
  amplitude_regularized (actualMomenta q) ε c 0 hε _ (actual_current_regularized q hq ε c hε)

/-- A genuinely joint continuous extension, not merely a diagonal power bound. -/
theorem actual_amplitude_removable (q : Fin m → R4) (hq : DirectionSeparation q)
    (ε : Parameter m → Fin (4+m) → R4) (c : Fin (4+m) → ColorIndex)
    (hε : ContinuousAt ε 0) :
    ∃ B : Parameter m → ℂ, ContinuousAt B 0 ∧ ∀ᶠ t in punctured m,
      monomial (softAllowance m) t • amplitude (actualMomenta q t) (ε t) c 0=B t :=
  (actual_amplitude_regularized q hq ε c hε).removable (fun _ => le_refl _)

/-- Joint and equal-ratio diagonal limits have the same explicitly constructed value. -/
theorem actual_amplitude_joint_diagonal (q : Fin m → R4) (hq : DirectionSeparation q)
    (ε : Parameter m → Fin (4+m) → R4) (c : Fin (4+m) → ColorIndex)
    (hε : ContinuousAt ε 0) :
    ∃ L : ℂ,
      Tendsto (fun t => monomial (softAllowance m) t • amplitude (actualMomenta q t) (ε t) c 0)
        (punctured m) (𝓝 L) ∧
      Tendsto (fun u : ℝ => monomial (softAllowance m) (diagonal m u) •
        amplitude (actualMomenta q (diagonal m u)) (ε (diagonal m u)) c 0)
        (𝓝[≠] (0 : ℝ)) (𝓝 L) := by
  let hR := actual_amplitude_regularized q hq ε c hε
  exact ⟨(hR.raise (fun _ => le_refl _)).regular 0,
    hR.joint_limit (fun _ => le_refl _),hR.diagonal_limit (fun _ => le_refl _)⟩

#print axioms actual_unit
#print axioms diagram_factored_of_data
#print axioms diagram_amputated_factored_of_data
#print axioms all_diagrams_amputated_factored
#print axioms actual_amplitude_regularized
#print axioms actual_amplitude_removable
#print axioms actual_amplitude_joint_diagonal
end Color.TreeJointChannelBridge
