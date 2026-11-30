import GluonHardness.TreeChannelClassification
import GluonHardness.TreeSoftRegularization

/-! Actual subset channel factors supply every internal tree propagator.
The full external root propagator is never required. -/
noncomputable section
namespace Color.TreeChannelDiagramBridge
open FourGluonSeed TreeAmplitudeModel TreePartitions TreeCurrentContinuity
open TreeSoftPowerBudget TreeChannelFactors TreeChannelClassification TreeSoftRegularization
open Filter Topology

theorem diagram_factored_of_channels {n : ℕ} (H : Finset (Fin n)) (h : ℕ)
    (p : ℝ → Fin n → R4) (S : Finset (Fin n)) (T : Tree n) (hT : T ∈ diagrams S)
    (hF : ∀ A ⊆ S, 2 ≤ A.card → Nonempty (Factor
      (fun t => dot (subsetMomentum (p t) A) (subsetMomentum (p t) A))
      (denominatorWeight h (A ∩ H).card).toNat)) : FactoredTree H h p T := by
  induction T generalizing S with
  | leaf i => trivial
  | cubic T U ihT ihU =>
    let P := cubicPartition (⟨(T,U),hT⟩ : CubicCut S)
    have hsub := TreeWardInduction.binary_subsets P
    have hch := cubic_children S T U hT
    refine ⟨ihT _ hch.1 (fun A hA h2 => hF A (hA.trans hsub.1) h2),
      ihU _ hch.2.1 (fun A hA h2 => hF A (hA.trans hsub.2) h2),?_⟩
    have hm := fun t => diagram_momentum (p t) (⟨Tree.cubic T U,hT⟩ : Diagram S)
    have hh := diagram_hardCount H S (⟨Tree.cubic T U,hT⟩ : Diagram S)
    have hc := binary_card_lt P
    have hp := Finset.card_pos.mpr P.property.1
    have hf := hF S Finset.Subset.rfl (by omega)
    simpa only [hm,hh] using hf
  | quartic T U V ihT ihU ihV =>
    let P := quarticPartition (⟨((T,U),V),hT⟩ : QuarticCut S)
    have hsub := ternary_subsets P
    have hch := quartic_children S T U V hT
    refine ⟨ihT _ hch.1 (fun A hA h2 => hF A (hA.trans hsub.1) h2),
      ihU _ hch.2.1 (fun A hA h2 => hF A (hA.trans hsub.2.1) h2),
      ihV _ hch.2.2.1 (fun A hA h2 => hF A (hA.trans hsub.2.2) h2),?_⟩
    have hm := fun t => diagram_momentum (p t) (⟨Tree.quartic T U V,hT⟩ : Diagram S)
    have hh := diagram_hardCount H S (⟨Tree.quartic T U V,hT⟩ : Diagram S)
    have hc := ternary_card_lt P
    have hp := Finset.card_pos.mpr P.property.1
    have hf := hF S Finset.Subset.rfl (by omega)
    simpa only [hm,hh] using hf

theorem diagram_amputated_factored_of_channels {n : ℕ} (H : Finset (Fin n)) (h : ℕ)
    (p : ℝ → Fin n → R4) (S : Finset (Fin n)) (T : Tree n) (hT : T ∈ diagrams S)
    (hF : ∀ A ⊆ S, 2 ≤ A.card → A.card < S.card → Nonempty (Factor
      (fun t => dot (subsetMomentum (p t) A) (subsetMomentum (p t) A))
      (denominatorWeight h (A ∩ H).card).toNat)) : AmputatedFactoredTree H h p T := by
  cases T with
  | leaf i => trivial
  | cubic T U =>
    let P := cubicPartition (⟨(T,U),hT⟩ : CubicCut S)
    have hsub := TreeWardInduction.binary_subsets P
    have hc := binary_card_lt P
    have hch := cubic_children S T U hT
    exact ⟨diagram_factored_of_channels H h p _ T hch.1 (fun A hA h2 =>
      hF A (hA.trans hsub.1) h2 ((Finset.card_le_card hA).trans_lt hc.1)),
      diagram_factored_of_channels H h p _ U hch.2.1 (fun A hA h2 =>
      hF A (hA.trans hsub.2) h2 ((Finset.card_le_card hA).trans_lt hc.2))⟩
  | quartic T U V =>
    let P := quarticPartition (⟨((T,U),V),hT⟩ : QuarticCut S)
    have hsub := ternary_subsets P
    have hc := ternary_card_lt P
    have hch := quartic_children S T U V hT
    exact ⟨diagram_factored_of_channels H h p _ T hch.1 (fun A hA h2 =>
      hF A (hA.trans hsub.1) h2 ((Finset.card_le_card hA).trans_lt hc.1)),
      diagram_factored_of_channels H h p _ U hch.2.1 (fun A hA h2 =>
      hF A (hA.trans hsub.2.1) h2 ((Finset.card_le_card hA).trans_lt hc.2.1)),
      diagram_factored_of_channels H h p _ V hch.2.2.1 (fun A hA h2 =>
      hF A (hA.trans hsub.2.2) h2 ((Finset.card_le_card hA).trans_lt hc.2.2))⟩

theorem hard_support_card {n : ℕ} (H : Finset (Fin n)) (root : Fin n) (hroot : root ∈ H) :
    ((Finset.univ.erase root) ∩ H).card = H.card-1 := by
  have he : (Finset.univ.erase root) ∩ H = H.erase root := by ext i; simp
  rw [he,Finset.card_erase_of_mem hroot]

theorem proper_channel_complement_card {n : ℕ} (root : Fin n) (A : Finset (Fin n))
    (hlt : A.card < (Finset.univ.erase root).card) : 2 ≤ (Finset.univ \ A).card := by
  rw [Finset.card_sdiff,Finset.inter_univ,Finset.card_univ,Fintype.card_fin]
  have he : (Finset.univ.erase root).card = n-1 := by simp
  omega

/-- All internal propagated branches of every actual full-root diagram have
constructed channel factors. Only proper subchannels are requested. -/
theorem all_diagrams_amputated_factored {n : ℕ} (p : ℝ → Fin n → R4) (q : Fin n → R4)
    (H : Finset (Fin n)) (root : Fin n) (hroot : root ∈ H) (hH : 3 ≤ H.card)
    (hp : ContinuousAt p 0)
    (hs : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, i ∉ H → p t i = t • q i)
    (hn : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i ∈ H, dot (p t i) (p t i) = 0)
    (hc : ∀ᶠ t in 𝓝 (0 : ℝ), subsetMomentum (p t) Finset.univ = 0)
    (hg : GenericChannels (p 0) q H) :
    ∀ T : Diagram (Finset.univ.erase root),
      AmputatedFactoredTree H ((Finset.univ.erase root) ∩ H).card p T.val := by
  intro T
  rw [hard_support_card H root hroot]
  apply diagram_amputated_factored_of_channels H (H.card-1) p _ T.val T.property
  intro A hA h2 hlt
  exact ⟨channelFactor p q H root hroot hH hp hs hn hc hg A hA h2
    (proper_channel_complement_card root A hlt)⟩

/-- Actual finite-current regularization with no assumed channel-factor interface. -/
def fullRoot_current_regularized {n : ℕ} (p ε : ℝ → Fin n → R4) (q : Fin n → R4)
    (c : Fin n → ColorIndex) (H : Finset (Fin n)) (root : Fin n)
    (hroot : root ∈ H) (hH : 3 ≤ H.card) (hp : ContinuousAt p 0) (hε : ContinuousAt ε 0)
    (hs : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, i ∉ H → p t i = t • q i)
    (hn : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i ∈ H, dot (p t i) (p t i) = 0)
    (hc : ∀ᶠ t in 𝓝 (0 : ℝ), subsetMomentum (p t) Finset.univ = 0)
    (hg : GenericChannels (p 0) q H) :
    Regularized (fun t => amputatedCurrent (p t) (ε t) c (Finset.univ.erase root))
      ((Finset.univ.erase root) \ H).card :=
  amputatedCurrent_soft_regularized H (Finset.univ.erase root)
    (by rw [hard_support_card H root hroot]; omega) p ε q c hp hε hs
    (all_diagrams_amputated_factored p q H root hroot hH hp hs hn hc hg)

#print axioms diagram_factored_of_channels
#print axioms diagram_amputated_factored_of_channels
#print axioms all_diagrams_amputated_factored
#print axioms fullRoot_current_regularized
end Color.TreeChannelDiagramBridge
