import GluonHardness.GadgetSelection
import GluonHardness.EdgeColoredGadget
import GluonHardness.MedialChromatic

/-! Coefficients at total degree 2m for squared samples of the literal f graphs. -/
noncomputable section
namespace Color.SquaredGadgetSelection
open GadgetSelection GadgetPowers
open scoped BigOperators

def combine {m : ℕ} (h j : Histogram.FixedTotal m) : Histogram.FixedTotal (2*m) :=
  ⟨⟨h.val.h1 + j.val.h1, h.val.h20 + j.val.h20, h.val.h27 + j.val.h27,
     h.val.hs + j.val.hs, h.val.ha + j.val.ha⟩, by
     have hh := h.property
     have hj := j.property
     dsimp [Histogram.total] at hh hj ⊢
     omega⟩

theorem combine_product {m : ℕ} (h j : Histogram.FixedTotal m) :
    (combine h j).val.product = h.val.product * j.val.product := by
  simp only [combine, Histogram.product, pow_add]
  ring

/-- Push the products of two coefficients onto their common doubled histogram. -/
def doubled {m : ℕ} (c : Histogram.FixedTotal m → ℝ) (d : Histogram.FixedTotal (2*m)) : ℝ :=
  ∑ h, ∑ j, if combine h j = d then c h * c j else 0

theorem doubled_weight {m : ℕ} (c : Histogram.FixedTotal m → ℝ)
    (w : Histogram.FixedTotal (2*m) → ℝ) :
    ∑ d, doubled c d * w d = ∑ h, ∑ j, c h * c j * w (combine h j) := by
  classical
  simp only [doubled, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro h _
  rw [Finset.sum_comm]
  simp

theorem squared_moments {m : ℕ} (c : Histogram.FixedTotal m → ℝ) (k : ℕ) :
    (∑ h, c h * (h.val.product : ℝ)^k)^2 =
      ∑ d, doubled c d * (d.val.product : ℝ)^k := by
  rw [doubled_weight, sq, Finset.sum_mul]
  simp only [Finset.mul_sum, combine_product, Nat.cast_mul, mul_pow]
  apply Finset.sum_congr rfl
  intro h _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem squared_selection {m : ℕ} (c : Histogram.FixedTotal m → ℝ) :
    (∑ h ∈ Finset.univ with h.val.h1 = 0, c h)^2 =
      ∑ d ∈ Finset.univ with d.val.h1 = 0, doubled c d := by
  classical
  let w : Histogram.FixedTotal (2*m) → ℝ := fun d => if d.val.h1 = 0 then 1 else 0
  have hw := doubled_weight c w
  simp only [w, mul_ite, mul_one, mul_zero, ← Finset.sum_filter] at hw
  rw [hw, sq, Finset.sum_mul]
  simp only [Finset.mul_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro h _
  by_cases hh : h.val.h1 = 0 <;> simp [combine, hh]

/-- Raw graph replies are squared. Restore the graph normalization before interpolation. -/
def recoverSquare (m : ℕ) (replies : Fin (queryCount (2*m)) → ℝ) : ℝ :=
  recoverHardTensor (2*m) (fun i => replies i * 2^(12*m*(i.val+1)))

theorem recoverSquare_correct {m e : ℕ} (W : ClosedFourWiring m e) :
    recoverSquare m (fun i =>
      ClosedColorGraph.fEvaluation (EdgeColoredGadget.colorOrderedQueryGraph W i.val)^2) =
      (W.network.evaluate (TensorNetwork.ofCurried hardTensor))^2 := by
  classical
  let c := W.network.histogramCoefficient localProjectors
  have samples : (fun i : Fin (queryCount (2*m)) =>
        ClosedColorGraph.fEvaluation (EdgeColoredGadget.colorOrderedQueryGraph W i.val)^2 *
          2^(12*m*(i.val+1))) =
      fun i => ∑ j : Fin (queryCount (2*m)),
        doubled c (histogramEnumeration (2*m) j) * histogramBases (2*m) j ^ (i.val+1) := by
    funext i
    rw [EdgeColoredGadget.colorOrderedQuery_fEvaluation, ChainGadget.queryGraph_squared_evaluation,
      div_mul_cancel₀ _ (by positivity), gadget_chain_network_expansion, squared_moments]
    exact ((histogramEnumeration (2*m)).sum_comp (fun d =>
      doubled c d * (d.val.product : ℝ)^(i.val+1))).symm
  unfold recoverSquare recoverHardTensor
  rw [samples, recoverPositiveMoments_correct _ _ (histogramBases_injective _) (histogramBases_ne_zero _),
    hardTensor_network_selection, squared_selection]
  simp [c]

#print axioms squared_moments
#print axioms squared_selection
#print axioms recoverSquare_correct
end Color.SquaredGadgetSelection
