import GluonHardness.ChainGadget
import GluonHardness.HardTensorRecovery
import GluonHardness.GraphBounds
import GluonHardness.BipartiteGadget
import GluonHardness.EdgeColoredGadget

namespace Color.FiniteGraphReduction
open GadgetSelection ChainGadget

/-- The largest exponent used to undo the G=2f normalization in these queries. -/
def scaleBits (m : ℕ) : ℕ := 6*m*(m+1)^4

def requiredBits (m : ℕ) : ℕ := guardBits m + 3*m + 1 + scaleBits m

noncomputable def rescaleSamples (m : ℕ) (y : Fin (queryCount m) → ℝ) :
    Fin (queryCount m) → ℝ := fun i => (2 : ℝ)^(6*m*(i.val+1)) * y i

theorem query_vertices_bound (m : ℕ) (i : Fin (queryCount m)) :
    (m*(i.val+1))*6 ≤ scaleBits m := by
  have h := sample_exponent_le m i
  unfold scaleBits
  nlinarith

theorem sample_eq_scaled_f {m e : ℕ} (W : ClosedFourWiring m e)
    (i : Fin (queryCount m)) :
    gadgetChainSamples W.network i =
      (2 : ℝ)^(6*m*(i.val+1)) * ClosedColorGraph.fEvaluation (queryGraph W i.val) := by
  rw [queryGraph_evaluation]
  unfold gadgetChainSamples
  field_simp

/-- A concrete reduction from approximate f-only cubic query contractions to
the exact integer numerator of the selected I-U/8 contraction. This is an
algebraic oracle/precision result, not a machine-time or hardness theorem. -/
theorem recover_from_cubic_queries {m e : ℕ} (W : ClosedFourWiring m e)
    (y : Fin (queryCount m) → ℝ) (δ : ℝ) (hδ : 0 ≤ δ)
    (he : ∀ i, |y i - ClosedColorGraph.fEvaluation (queryGraph W i.val)| ≤ δ)
    (hsmall : δ < 1 / (2 : ℝ)^(requiredBits m)) :
    Int.floor ((8 : ℝ)^m * recoverHardTensor m (rescaleSamples m y) + 1/2) =
      W.network.evaluate hardInteger := by
  let Δ : ℝ := (2 : ℝ)^(scaleBits m) * δ
  apply recover_hardInteger W.network (rescaleSamples m y) Δ
  · dsimp [Δ]; positivity
  · intro i
    rw [sample_eq_scaled_f]
    unfold rescaleSamples
    rw [← mul_sub, abs_mul, abs_of_pos (pow_pos (by norm_num) _)]
    calc
      _ ≤ (2 : ℝ)^(6*m*(i.val+1)) * δ :=
        mul_le_mul_of_nonneg_left (he i) (by positivity)
      _ ≤ Δ := by
        apply mul_le_mul_of_nonneg_right _ hδ
        apply pow_le_pow_right₀ (by norm_num)
        have h := query_vertices_bound m i
        simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h
  · have hp : (0 : ℝ) < 2^(scaleBits m) := by positivity
    have h := mul_lt_mul_of_pos_left hsmall hp
    change Δ < _ at h
    calc
      Δ < (2 : ℝ)^(scaleBits m) * (1 / (2 : ℝ)^(requiredBits m)) := h
      _ = 1 / (2 : ℝ)^(guardBits m + 3*m + 1) := by
        unfold requiredBits
        rw [pow_add]
        field_simp

#print axioms query_vertices_bound
#print axioms sample_eq_scaled_f
#print axioms recover_from_cubic_queries

/-- The concrete recovery uses only bipartite cubic graphs when the source
wiring connects input ports to output ports. This does not assume that a
particular medial graph has this wiring; that source construction is separate. -/
theorem directed_bipartite_reduction {m e : ℕ} (W : ClosedFourWiring m e)
    (hW : BipartiteGadget.DirectedWiring W) :
    (∀ i : Fin (queryCount m), BipartiteGadget.IsBipartite (queryGraph W i.val)) ∧
    (∀ (y : Fin (queryCount m) → ℝ) (δ : ℝ), 0 ≤ δ →
      (∀ i, |y i - ClosedColorGraph.fEvaluation (queryGraph W i.val)| ≤ δ) →
      δ < 1 / (2 : ℝ)^(requiredBits m) →
      Int.floor ((8 : ℝ)^m * recoverHardTensor m (rescaleSamples m y) + 1/2) =
        W.network.evaluate hardInteger) := by
  exact ⟨fun i => BipartiteGadget.queryGraph_bipartite W hW i.val,
    fun y δ hδ he hsmall => recover_from_cubic_queries W y δ hδ he hsmall⟩

#print axioms directed_bipartite_reduction

/-- Explicitly edge-colored, color-ordered cubic queries suffice for every
closed four-port source wiring, without a bipartite/directed-wiring premise. -/
theorem recover_from_colored_queries {m e : ℕ} (W : ClosedFourWiring m e)
    (y : Fin (queryCount m) → ℝ) (δ : ℝ) (hδ : 0 ≤ δ)
    (he : ∀ i, |y i - ClosedColorGraph.fEvaluation
      (EdgeColoredGadget.colorOrderedQueryGraph W i.val)| ≤ δ)
    (hsmall : δ < 1 / (2 : ℝ)^(requiredBits m)) :
    Int.floor ((8 : ℝ)^m * recoverHardTensor m (rescaleSamples m y) + 1/2) =
      W.network.evaluate hardInteger := by
  apply recover_from_cubic_queries W y δ hδ _ hsmall
  intro i
  simpa only [EdgeColoredGadget.colorOrderedQuery_fEvaluation] using he i

theorem colored_queries_proper {m e : ℕ} (W : ClosedFourWiring m e)
    (i : Fin (queryCount m)) :
    EdgeColoredGadget.ProperEdgeColoring (EdgeColoredGadget.colorOrderedQueryGraph W i.val)
      EdgeColoredGadget.expandedEdgeLabel :=
  EdgeColoredGadget.colorOrderedGraph_proper (chainWiring W i.val)

#print axioms recover_from_colored_queries
#print axioms colored_queries_proper
end Color.FiniteGraphReduction
