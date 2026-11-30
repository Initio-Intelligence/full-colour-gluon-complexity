import GluonHardness.GadgetPowers
import GluonHardness.Interpolation
import GluonHardness.InterpolationRecovery
import Mathlib.Data.Fintype.EquivFin

/-!
# Concrete singlet removal and gadget-chain interpolation

The zero-label projector is identified with the actual cup-cap tensor
divided by eight. The no-singlet sum is consequently the explicit tensor
`I - U/8`; this is proved from the finite certificate, not assumed.
-/

namespace Color.GadgetSelection

open GadgetPowers

/-- A finite kernel check identifies the exact table `Q0` with `15 U`. -/
theorem Q0_eq_scale_cupCap : Q0 = tensorScale 15 cupCap := by
  have h : ∀ a b c d : ColorIndex,
      Q0 a b c d = tensorScale 15 cupCap a b c d := by decide
  funext a b c d
  exact h a b c d

/-- The actual normalized zero-label tensor is `U/8`. -/
theorem normalizedProjector_zero (a b c d : ColorIndex) :
    normalizedProjector 0 a b c d = interpretTensor cupCap a b c d / 8 := by
  change (120 : ℝ)⁻¹ * interpretTensor Q0 a b c d = _
  rw [Q0_eq_scale_cupCap]
  simp only [interpretTensor, tensorScale, interpret_scale]
  norm_num
  ring

/-- Completeness evaluated at each tensor entry. -/
theorem normalizedProjector_sum_apply (a b c d : ColorIndex) :
    (∑ j : Fin 5, normalizedProjector j a b c d) =
      interpretTensor identity a b c d := by
  calc
    _ = (∑ j : Fin 5, projectorMatrix j) (a, b) (c, d) := by
      simp [normalizedProjector, matrixTensor, Matrix.sum_apply]
    _ = (1 : Matrix PairIndex PairIndex ℝ) (a, b) (c, d) := by
      rw [projectorMatrix_sum]
    _ = _ := by rw [← tensorMatrix_interpret_identity]; rfl

/-- The concrete four-leg tensor `I - U/8`. -/
noncomputable def hardTensor : RealTensor4 := fun a b c d =>
  interpretTensor identity a b c d - interpretTensor cupCap a b c d / 8

theorem hardTensor_apply (a b c d : ColorIndex) :
    hardTensor a b c d =
      (if a = c ∧ b = d then (1 : ℝ) else 0) -
        (if a = b ∧ c = d then (1 : ℝ) else 0) / 8 := by
  unfold hardTensor interpretTensor identity cupCap
  split_ifs <;> norm_num [interpret]

/-- The sum of the actual four non-singlet projectors is the explicit hard tensor. -/
theorem withoutSinglet_eq_hardTensor :
    TensorNetwork.withoutSinglet localProjectors = TensorNetwork.ofCurried hardTensor := by
  funext a
  have hs := normalizedProjector_sum_apply (a 0) (a 1) (a 2) (a 3)
  rw [Fin.sum_univ_five] at hs
  have h0 := normalizedProjector_zero (a 0) (a 1) (a 2) (a 3)
  simp [TensorNetwork.withoutSinglet, localProjectors, TensorNetwork.ofCurried,
    Finset.sum_filter, Fin.sum_univ_five, hardTensor]
  linarith

/-- The explicit `I-U/8` contraction selects zero-singlet histogram coefficients. -/
theorem hardTensor_network_selection {m e : ℕ} (N : TensorNetwork m e) :
    N.evaluate (TensorNetwork.ofCurried hardTensor) =
      ∑ h ∈ Finset.univ with h.val.h1 = 0, N.histogramCoefficient localProjectors h := by
  rw [← withoutSinglet_eq_hardTensor]
  exact N.evaluate_withoutSinglet localProjectors

/-- The same concrete coefficients control every actual gadget-chain power
and the explicit `I-U/8` network. -/
theorem actual_gadget_expansion_and_selection {m e : ℕ} (N : TensorNetwork m e) :
    ∃ c : Histogram.FixedTotal m → ℝ,
      (∀ k : ℕ,
        N.evaluate (TensorNetwork.ofCurried (realTensorPower (interpretTensor Y) k)) =
          ∑ h : Histogram.FixedTotal m, c h * (h.val.product : ℝ) ^ k) ∧
      N.evaluate (TensorNetwork.ofCurried hardTensor) =
        ∑ h ∈ Finset.univ with h.val.h1 = 0, c h := by
  refine ⟨N.histogramCoefficient localProjectors, ?_, ?_⟩
  · exact fun k => gadget_chain_network_expansion N k
  · exact hardTensor_network_selection N

/-- The already proved Vandermonde uniqueness theorem, reindexed over the
entire finite set of fixed-total histograms. -/
theorem fixedTotal_coefficients_unique {m : ℕ}
    (c d : Histogram.FixedTotal m → ℝ)
    (hs : ∀ i : Fin (Fintype.card (Histogram.FixedTotal m)),
      (∑ h : Histogram.FixedTotal m, c h * (h.val.product : ℝ) ^ (i.val + 1)) =
      (∑ h : Histogram.FixedTotal m, d h * (h.val.product : ℝ) ^ (i.val + 1))) :
    c = d := by
  classical
  let enum := (Fintype.equivFin (Histogram.FixedTotal m)).symm
  let hist : Fin (Fintype.card (Histogram.FixedTotal m)) → Histogram :=
    fun j => (enum j).val
  have hi : Function.Injective hist := by
    intro i j hij
    apply enum.injective
    exact Subtype.ext hij
  have ht : ∀ j, (hist j).total = m := fun j => (enum j).property
  have he : (fun j => c (enum j)) = (fun j => d (enum j)) := by
    apply histogram_coefficients_unique hist hi ht
    intro i
    calc
      (∑ j, c (enum j) * ((hist j).product : ℝ) ^ (i.val + 1)) =
          ∑ h : Histogram.FixedTotal m, c h * (h.val.product : ℝ) ^ (i.val + 1) :=
        enum.sum_comp (fun h => c h * (h.val.product : ℝ) ^ (i.val + 1))
      _ = ∑ h : Histogram.FixedTotal m, d h * (h.val.product : ℝ) ^ (i.val + 1) := hs i
      _ = ∑ j, d (enum j) * ((hist j).product : ℝ) ^ (i.val + 1) :=
        (enum.sum_comp (fun h => d h * (h.val.product : ℝ) ^ (i.val + 1))).symm
  funext h
  have hh := congrFun he (enum.symm h)
  simpa only [Equiv.apply_symm_apply] using hh

/-- Equal actual gadget-chain samples at the first `card(FixedTotal m)`
positive powers force equality of all actual histogram coefficients. -/
theorem same_chain_samples_imply_same_coefficients {m e f : ℕ}
    (N : TensorNetwork m e) (M : TensorNetwork m f)
    (hs : ∀ i : Fin (Fintype.card (Histogram.FixedTotal m)),
      N.evaluate (TensorNetwork.ofCurried
        (realTensorPower (interpretTensor Y) (i.val + 1))) =
      M.evaluate (TensorNetwork.ofCurried
        (realTensorPower (interpretTensor Y) (i.val + 1)))) :
    N.histogramCoefficient localProjectors = M.histogramCoefficient localProjectors := by
  apply fixedTotal_coefficients_unique
  intro i
  simpa only [gadget_chain_network_expansion] using hs i

/-- The explicit `I-U/8` contraction is determined by those finitely many
actual gadget-chain samples, for networks with the same number of sites. -/
theorem same_chain_samples_imply_same_selection {m e f : ℕ}
    (N : TensorNetwork m e) (M : TensorNetwork m f)
    (hs : ∀ i : Fin (Fintype.card (Histogram.FixedTotal m)),
      N.evaluate (TensorNetwork.ofCurried
        (realTensorPower (interpretTensor Y) (i.val + 1))) =
      M.evaluate (TensorNetwork.ofCurried
        (realTensorPower (interpretTensor Y) (i.val + 1)))) :
    N.evaluate (TensorNetwork.ofCurried hardTensor) =
      M.evaluate (TensorNetwork.ofCurried hardTensor) := by
  have hc := same_chain_samples_imply_same_coefficients N M hs
  rw [hardTensor_network_selection, hardTensor_network_selection, hc]

/-- The number of positive-power samples used by the reconstruction formula. -/
noncomputable def queryCount (m : ℕ) : ℕ := Fintype.card (Histogram.FixedTotal m)

theorem queryCount_le (m : ℕ) : queryCount m ≤ (m + 1) ^ 4 :=
  Histogram.card_fixedTotal_le m

/-- A fixed finite indexing of all histograms; no algorithmic cost is asserted. -/
noncomputable def histogramEnumeration (m : ℕ) :
    Fin (queryCount m) ≃ Histogram.FixedTotal m :=
  (Fintype.equivFin (Histogram.FixedTotal m)).symm

/-- The actual interpolation bases in this fixed indexing. -/
noncomputable def histogramBases (m : ℕ) (j : Fin (queryCount m)) : ℝ :=
  ((histogramEnumeration m j).val.product : ℝ)

theorem histogramBases_injective (m : ℕ) : Function.Injective (histogramBases m) := by
  intro i j he
  apply (histogramEnumeration m).injective
  apply Histogram.product_injective m
  have he' : (((histogramEnumeration m i).val.product : ℕ) : ℝ) =
      (((histogramEnumeration m j).val.product : ℕ) : ℝ) := he
  exact_mod_cast he'

theorem histogramBases_ne_zero (m : ℕ) (j : Fin (queryCount m)) :
    histogramBases m j ≠ 0 := by
  unfold histogramBases
  exact_mod_cast Histogram.product_ne_zero (histogramEnumeration m j).val

/-- The concrete query vector consists of actual chain contractions at powers `1,...,N`. -/
noncomputable def gadgetChainSamples {m e : ℕ} (N : TensorNetwork m e) :
    Fin (queryCount m) → ℝ := fun i =>
  N.evaluate (TensorNetwork.ofCurried
    (realTensorPower (interpretTensor Y) (i.val + 1)))

theorem sample_exponent_le (m : ℕ) (i : Fin (queryCount m)) :
    i.val + 1 ≤ (m + 1) ^ 4 :=
  (Nat.add_one_le_of_lt i.is_lt).trans (queryCount_le m)

/-- Explicit inverse-Vandermonde reconstruction followed by zero-singlet selection.
This is a noncomputable real-algebraic formula, not a machine-runtime claim. -/
noncomputable def recoverHardTensor (m : ℕ) (samples : Fin (queryCount m) → ℝ) : ℝ :=
  ∑ h ∈ Finset.univ with h.val.h1 = 0,
    recoverPositiveMoments (histogramBases m) samples ((histogramEnumeration m).symm h)

/-- The explicit inverse formula recovers all actual histogram coefficients. -/
theorem recover_gadgetChain_coefficients {m e : ℕ} (N : TensorNetwork m e) :
    recoverPositiveMoments (histogramBases m) (gadgetChainSamples N) =
      fun j => N.histogramCoefficient localProjectors (histogramEnumeration m j) := by
  have hm : gadgetChainSamples N =
      fun i => ∑ j : Fin (queryCount m),
        N.histogramCoefficient localProjectors (histogramEnumeration m j) *
          histogramBases m j ^ (i.val + 1) := by
    funext i
    rw [gadgetChainSamples, gadget_chain_network_expansion]
    exact ((histogramEnumeration m).sum_comp (fun h =>
      N.histogramCoefficient localProjectors h * (h.val.product : ℝ) ^ (i.val + 1))).symm
  rw [hm]
  exact recoverPositiveMoments_correct (histogramBases m)
    (fun j => N.histogramCoefficient localProjectors (histogramEnumeration m j))
    (histogramBases_injective m) (histogramBases_ne_zero m)

/-- Applying the fixed reconstruction functional to actual chain queries returns
the explicit `I-U/8` contraction. No expansion or spectral assumption is supplied. -/
theorem recoverHardTensor_correct {m e : ℕ} (N : TensorNetwork m e) :
    recoverHardTensor m (gadgetChainSamples N) =
      N.evaluate (TensorNetwork.ofCurried hardTensor) := by
  unfold recoverHardTensor
  rw [recover_gadgetChain_coefficients]
  simp only [Equiv.apply_symm_apply]
  exact (hardTensor_network_selection N).symm

#print axioms Q0_eq_scale_cupCap
#print axioms normalizedProjector_zero
#print axioms withoutSinglet_eq_hardTensor
#print axioms hardTensor_network_selection
#print axioms actual_gadget_expansion_and_selection
#print axioms fixedTotal_coefficients_unique
#print axioms same_chain_samples_imply_same_coefficients
#print axioms same_chain_samples_imply_same_selection
#print axioms queryCount_le
#print axioms recover_gadgetChain_coefficients
#print axioms recoverHardTensor_correct

end Color.GadgetSelection
