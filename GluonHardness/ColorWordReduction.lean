import GluonHardness.ThreeLayerTrace
import GluonHardness.LocalChannelPass
import GluonHardness.FiniteGraphReduction

noncomputable section
namespace Color.ColorWordReduction
open ThreeLayerTrace DipoleWordBounds LocalChannelPass
open scoped MatrixOrder ComplexOrder

def inverseTraceScale (v : ℕ) : ℝ := (8 : ℝ)^v / ((3 : ℝ)^v * (2 : ℝ)^(v/2))

theorem inverseTraceScale_nonneg (v : ℕ) : 0 ≤ inverseTraceScale v := by
  unfold inverseTraceScale
  positivity

theorem inverseTraceScale_le (v : ℕ) : inverseTraceScale v ≤ (8 : ℝ)^v := by
  apply div_le_self (by positivity)
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))

theorem rescaled_graph_trace {v e : ℕ} (g : ClosedColorGraph.CubicGraph v e)
    (label : Fin e → Fin 3) (hlabel : ∀ x p, label (g.incidence (x,p)).1 = p) :
    inverseTraceScale v * (Matrix.trace (wordObservable (graphWord g label)) / (8 : ℂ)^v).re =
      ClosedColorGraph.fEvaluation g := by
  have h : (inverseTraceScale v : ℂ) *
      (Matrix.trace (wordObservable (graphWord g label)) / (8 : ℂ)^v) =
      (ClosedColorGraph.fEvaluation g : ℂ) := by
    rw [graphWord_normalized_trace g label hlabel]
    unfold inverseTraceScale
    push_cast
    field_simp
  have hr := congrArg Complex.re h
  simpa using hr

/-- Actual local-channel mixing gives a controlled approximation of the graph
contraction after applying the known positive normalization. -/
theorem mixed_graph_error {v e : ℕ} (g : ClosedColorGraph.CubicGraph v e)
    (label : Fin e → Fin 3) (hlabel : ∀ x p, label (g.incidence (x,p)).1 = p)
    (L k : ℕ) (ρ : StateMatrix v) (hρ : ρ.PosSemidef) (ht : Matrix.trace ρ = 1)
    (hk : L + mixingGuard v (graphWord g label).length ≤ k) :
    |inverseTraceScale v *
      (Matrix.trace (((localPass v)^[k] ρ) * wordObservable (graphWord g label))).re -
      ClosedColorGraph.fEvaluation g| ≤ (8 : ℝ)^v * (1/2 : ℝ)^L := by
  have h := localPass_word_error_le_dyadic (graphWord g label) L k ρ hρ ht hk
  have hr : |(Matrix.trace (((localPass v)^[k] ρ) * wordObservable (graphWord g label))).re -
      (Matrix.trace (wordObservable (graphWord g label)) / (8 : ℂ)^v).re| ≤ (1/2 : ℝ)^L := by
    exact (Complex.abs_re_le_norm _).trans h
  rw [← rescaled_graph_trace g label hlabel, ← mul_sub, abs_mul,
    abs_of_nonneg (inverseTraceScale_nonneg v)]
  exact mul_le_mul (inverseTraceScale_le v) hr (abs_nonneg _) (by positivity)

/-- An additional absolute sample error adds to the proved mixing error. -/
theorem sampled_graph_error {v e : ℕ} (g : ClosedColorGraph.CubicGraph v e)
    (label : Fin e → Fin 3) (hlabel : ∀ x p, label (g.incidence (x,p)).1 = p)
    (L k : ℕ) (ρ : StateMatrix v) (hρ : ρ.PosSemidef) (ht : Matrix.trace ρ = 1)
    (hk : L + mixingGuard v (graphWord g label).length ≤ k)
    (z : ℝ) (hz : |z - (Matrix.trace (((localPass v)^[k] ρ) *
      wordObservable (graphWord g label))).re| ≤ (1/2 : ℝ)^L) :
    |inverseTraceScale v * z - ClosedColorGraph.fEvaluation g| ≤
      2 * (8 : ℝ)^v * (1/2 : ℝ)^L := by
  let a := (Matrix.trace (((localPass v)^[k] ρ) * wordObservable (graphWord g label))).re
  have h1 : |inverseTraceScale v*z - inverseTraceScale v*a| ≤ (8 : ℝ)^v*(1/2 : ℝ)^L := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (inverseTraceScale_nonneg v)]
    exact mul_le_mul (inverseTraceScale_le v) hz (abs_nonneg _) (by positivity)
  have h2 := mixed_graph_error g label hlabel L k ρ hρ ht hk
  have htri := abs_sub_le (inverseTraceScale v*z) (inverseTraceScale v*a)
    (ClosedColorGraph.fEvaluation g)
  change |inverseTraceScale v*a - ClosedColorGraph.fEvaluation g| ≤ _ at h2
  linarith

#print axioms inverseTraceScale_le
#print axioms rescaled_graph_trace
#print axioms mixed_graph_error
#print axioms sampled_graph_error

theorem rescaled_error_budget (B V v : ℕ) (hv : v ≤ V) :
    2 * (8 : ℝ)^v * (1/2 : ℝ)^(B+3*V+2) ≤ (1/2 : ℝ)^(B+1) := by
  calc
    _ ≤ 2 * (8 : ℝ)^V * (1/2 : ℝ)^(B+3*V+2) := by gcongr <;> norm_num
    _ = _ := by
      have h8 : (8 : ℝ)^V = (2 : ℝ)^(3*V) := by rw [pow_mul]; norm_num
      rw [h8]
      simp only [one_div_pow, pow_add]
      norm_num
      field_simp
      ring

open GadgetSelection FiniteGraphReduction

abbrev queryVertices (m : ℕ) (i : Fin (queryCount m)) : ℕ := (m*(i.val+1))*6

/-- One common absolute sample precision suffices for every color-word query. -/
def wordPrecision (m : ℕ) : ℕ := requiredBits m + 3*scaleBits m + 2

def rescaleWordSamples (m : ℕ) (z : Fin (queryCount m) → ℝ) : Fin (queryCount m) → ℝ :=
  fun i => inverseTraceScale (queryVertices m i) * z i

/-- A complete finite-dimensional algebraic reduction: approximate literal
dipole-word expectations after actual local mixing passes recover the exact
selected integer contraction. No physical oracle-access or runtime theorem
is assumed or asserted here. -/
theorem recover_from_mixed_color_words {m e : ℕ} (W : ClosedFourWiring m e)
    (ρ : (i : Fin (queryCount m)) → StateMatrix (queryVertices m i))
    (hρ : ∀ i, (ρ i).PosSemidef) (ht : ∀ i, Matrix.trace (ρ i) = 1)
    (k : Fin (queryCount m) → ℕ)
    (hk : ∀ i, wordPrecision m + mixingGuard (queryVertices m i) (queryWord W i.val).length ≤ k i)
    (z : Fin (queryCount m) → ℝ)
    (hz : ∀ i, |z i - (Matrix.trace (((localPass (queryVertices m i))^[k i] (ρ i)) *
      wordObservable (queryWord W i.val))).re| ≤ (1/2 : ℝ)^(wordPrecision m)) :
    Int.floor ((8 : ℝ)^m * recoverHardTensor m
      (rescaleSamples m (rescaleWordSamples m z)) + 1/2) = W.network.evaluate hardInteger := by
  apply recover_from_colored_queries W (rescaleWordSamples m z)
    ((1/2 : ℝ)^(requiredBits m+1)) (by positivity)
  · intro i
    have h := sampled_graph_error (EdgeColoredGadget.colorOrderedQueryGraph W i.val)
      EdgeColoredGadget.expandedEdgeLabel
      (EdgeColoredGadget.colorOrderedGraph_port_labels (ChainGadget.chainWiring W i.val))
      (wordPrecision m) (k i) (ρ i) (hρ i) (ht i) (hk i) (z i) (hz i)
    exact h.trans (rescaled_error_budget (requiredBits m) (scaleBits m)
      (queryVertices m i) (query_vertices_bound m i))
  · rw [pow_succ, one_div_pow]
    have hp : (0 : ℝ) < 1 / 2^(requiredBits m) := by positivity
    nlinarith

#print axioms rescaled_error_budget
#print axioms recover_from_mixed_color_words
end Color.ColorWordReduction
