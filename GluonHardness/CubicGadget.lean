import GluonHardness.RealBridge
import GluonHardness.TensorNetwork
import GluonHardness.ClosedColorGraph
import Mathlib.Tactic.FinCases

/-!
An open cubic graph has exactly three ordered ports per vertex, two ends per
internal edge, and one end per boundary port. The explicit six-vertex graph
below realizes the actual `Color.Y` tensor. No contraction equality is assumed.
-/
noncomputable section
namespace Color
open scoped BigOperators

structure OpenCubicGraph (vertices internalEdges boundaryPorts : ℕ) where
  incidence : (Fin vertices × Fin 3) ≃ ((Fin internalEdges × Fin 2) ⊕ Fin boundaryPorts)

namespace OpenCubicGraph

def portColor {v e b : ℕ} (H : OpenCubicGraph v e b)
    (χ : Fin e → ColorIndex) (β : Fin b → ColorIndex) (i : Fin v) (p : Fin 3) : ColorIndex :=
  match H.incidence (i,p) with
  | Sum.inl edge => χ edge.1
  | Sum.inr boundary => β boundary

noncomputable def evaluate {v e b : ℕ} (H : OpenCubicGraph v e b)
    (β : Fin b → ColorIndex) : ℝ :=
  ∑ χ : Fin e → ColorIndex, ∏ i : Fin v,
    interpret (G (H.portColor χ β i 0) (H.portColor χ β i 1) (H.portColor χ β i 2))

end OpenCubicGraph

/- Internal edges are ordered (w,z,u,v,e,g,h). Boundary ports are (a,b,c,d).
The six ordered vertices are (a,u,e), (c,v,e), (u,w,g), (v,z,g),
(w,b,h), (z,d,h), exactly the candidate theorem's ladder. -/
def ladderPort : (Fin 6 × Fin 3) → ((Fin 7 × Fin 2) ⊕ Fin 4) := fun q =>
  ![ ![Sum.inr 0, Sum.inl (2,0), Sum.inl (4,0)],
     ![Sum.inr 2, Sum.inl (3,0), Sum.inl (4,1)],
     ![Sum.inl (2,1), Sum.inl (0,0), Sum.inl (5,0)],
     ![Sum.inl (3,1), Sum.inl (1,0), Sum.inl (5,1)],
     ![Sum.inl (0,1), Sum.inr 1, Sum.inl (6,0)],
     ![Sum.inl (1,1), Sum.inr 3, Sum.inl (6,1)] ] q.1 q.2

def ladderPortInv : ((Fin 7 × Fin 2) ⊕ Fin 4) → (Fin 6 × Fin 3)
  | Sum.inl edge =>
      ![ ![(2,1), (4,0)], ![(3,1), (5,0)], ![(0,1), (2,0)],
         ![(1,1), (3,0)], ![(0,2), (1,2)], ![(2,2), (3,2)],
         ![(4,2), (5,2)] ] edge.1 edge.2
  | Sum.inr boundary => ![(0,0), (4,1), (1,0), (5,1)] boundary

def sixVertexGraph : OpenCubicGraph 6 7 4 where
  incidence := {
    toFun := ladderPort
    invFun := ladderPortInv
    left_inv := by decide +kernel
    right_inv := by decide +kernel }

/-- Peel off one edge color from a finite assignment sum. -/
theorem sum_edge_assignment_succ {n : ℕ} (f : (Fin (n+1) → ColorIndex) → ℝ) :
    (∑ χ : Fin (n+1) → ColorIndex, f χ) =
      ∑ x : ColorIndex, ∑ χ : Fin n → ColorIndex, f (Fin.cons x χ) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => ColorIndex)).sum_comp f]
  rw [Fintype.sum_prod_type]
  rfl

noncomputable def realG (a b c : ColorIndex) : ℝ := interpret (G a b c)

/-- The graph's contraction is a seven-edge sum of six actual G entries. -/
theorem sixVertexGraph_evaluate (a b c d : ColorIndex) :
    sixVertexGraph.evaluate ![a,b,c,d] =
      ∑ w : ColorIndex, ∑ z : ColorIndex, ∑ u : ColorIndex, ∑ v : ColorIndex,
      ∑ e : ColorIndex, ∑ g : ColorIndex, ∑ h : ColorIndex,
        realG a u e * realG c v e * realG u w g *
          realG v z g * realG w b h * realG z d h := by
  unfold OpenCubicGraph.evaluate
  simp only [sum_edge_assignment_succ]
  simp [OpenCubicGraph.portColor, sixVertexGraph, ladderPort,
    Fin.prod_univ_succ, Fin.cons, realG, mul_assoc]
  rfl

/-- Expansion from the original matrix-composition definition of Y, including
its external-port permutation (a,b;c,d) -> (a,c;b,d). -/
theorem Y_expanded (a b c d : ColorIndex) :
    interpret (Y a b c d) =
      ∑ w : ColorIndex, ∑ z : ColorIndex, ∑ u : ColorIndex, ∑ v : ColorIndex,
      ∑ e : ColorIndex, ∑ g : ColorIndex, ∑ h : ColorIndex,
        realG a u e * realG c v e * realG u w g *
          realG v z g * realG w b h * realG z d h := by
  simp only [Y, compose, X, interpret_sum8_finset, interpret_mul]
  simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro w hw
  apply Finset.sum_congr rfl
  intro z hz
  apply Finset.sum_congr rfl
  intro u hu
  apply Finset.sum_congr rfl
  intro v hv
  apply Finset.sum_congr rfl
  intro e he
  rw [Finset.sum_comm]
  simp only [realG, mul_assoc]

/-- The actual six-vertex cubic graph realizes the actual certified Y tensor. -/
theorem sixVertexGraph_realizes_Y (a b c d : ColorIndex) :
    sixVertexGraph.evaluate ![a,b,c,d] = interpret (Y a b c d) := by
  rw [sixVertexGraph_evaluate, Y_expanded]

/-- Boundary-indexed form used when substituting into an arbitrary network. -/
theorem sixVertexGraph_realizes_Y_ports (β : Fin 4 → ColorIndex) :
    sixVertexGraph.evaluate β = TensorNetwork.ofCurried (interpretTensor Y) β := by
  have hβ : ![β 0, β 1, β 2, β 3] = β := by
    funext p
    fin_cases p <;> rfl
  simpa only [hβ, TensorNetwork.ofCurried, interpretTensor] using
    sixVertexGraph_realizes_Y (β 0) (β 1) (β 2) (β 3)

/-- Explicit substitution: every original four-port site is replaced by six
ordered G vertices and seven fresh internal edges. Original edge colors are
χ; internal edge colors are ψ, independently indexed for every original site. -/
noncomputable def substitutedEvaluation {m e : ℕ} (N : TensorNetwork m e) : ℝ :=
  ∑ χ : Fin e → ColorIndex, ∑ ψ : Fin m → (Fin 7 → ColorIndex),
    ∏ i : Fin m, ∏ j : Fin 6,
      interpret (G
        (sixVertexGraph.portColor (ψ i) (N.localColors χ i) j 0)
        (sixVertexGraph.portColor (ψ i) (N.localColors χ i) j 1)
        (sixVertexGraph.portColor (ψ i) (N.localColors χ i) j 2))

/-- Substitution is derived from the definitions of both contractions and
finite product-of-sums, for every wiring, including closed networks. -/
theorem evaluate_Y_substitution {m e : ℕ} (N : TensorNetwork m e) :
    N.evaluate (TensorNetwork.ofCurried (interpretTensor Y)) = substitutedEvaluation N := by
  classical
  unfold TensorNetwork.evaluate TensorNetwork.evaluateAt substitutedEvaluation
  simp_rw [← sixVertexGraph_realizes_Y_ports]
  unfold OpenCubicGraph.evaluate
  simp_rw [Fintype.prod_sum]

/-- An ordinary closed four-port wiring, with the two ends of every edge
explicitly distinguished. -/
abbrev ClosedFourWiring (m e : ℕ) := (Fin m × Fin 4) ≃ (Fin e × Fin 2)

def ClosedFourWiring.network {m e : ℕ} (W : ClosedFourWiring m e) : TensorNetwork m e :=
  ⟨fun i p => (W (i,p)).1⟩

/-- The endpoint-bijection representation satisfies the existing network
predicate that every wire has exactly two incident ports. -/
theorem ClosedFourWiring.network_isClosed {m e : ℕ} (W : ClosedFourWiring m e) :
    W.network.IsClosed := by
  classical
  intro edge
  change (Finset.univ.filter fun q : Fin m × Fin 4 => (W q).1 = edge).card = 2
  rw [Finset.card_filter]
  rw [W.sum_comp (fun q : Fin e × Fin 2 => if q.1 = edge then (1 : ℕ) else 0)]
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_succ]
  simp [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq']

/-- All port incidences after substitution, before encoding product/sum vertex
and edge labels as consecutive finite ordinals. -/
def expandedPortEquiv {m e : ℕ} (W : ClosedFourWiring m e) :
    ((Fin m × Fin 6) × Fin 3) ≃ (((Fin m × Fin 7) ⊕ Fin e) × Fin 2) :=
  (Equiv.prodAssoc (Fin m) (Fin 6) (Fin 3)).trans
  ((Equiv.prodCongr (Equiv.refl _) sixVertexGraph.incidence).trans
  ((Equiv.prodSumDistrib (Fin m) (Fin 7 × Fin 2) (Fin 4)).trans
  ((Equiv.sumCongr (Equiv.prodAssoc (Fin m) (Fin 7) (Fin 2)).symm W).trans
  (Equiv.sumProdDistrib (Fin m × Fin 7) (Fin e) (Fin 2)).symm)))

def expandedEdgeEquiv {m e : ℕ} : ((Fin m × Fin 7) ⊕ Fin e) ≃ Fin (m*7+e) :=
  (Equiv.sumCongr finProdFinEquiv (Equiv.refl _)).trans finSumFinEquiv

/-- An actual closed cubic graph: exactly 6m vertices and 7m+e edges.
Every incidence is a proved equivalence; no degree condition is assumed. -/
def expandedCubicGraph {m e : ℕ} (W : ClosedFourWiring m e) :
    ClosedColorGraph.CubicGraph (m*6) (m*7+e) where
  incidence := (Equiv.prodCongr finProdFinEquiv.symm (Equiv.refl _)).trans
    ((expandedPortEquiv W).trans
    (Equiv.prodCongr expandedEdgeEquiv (Equiv.refl _)))

/-- Edge colors on the constructed graph, assembled from fresh internal colors
and the original network's wire colors. -/
def expandedColors {m e : ℕ} (χ : Fin e → ColorIndex)
    (ψ : Fin m → (Fin 7 → ColorIndex)) : Fin (m*7+e) → ColorIndex :=
  fun edge => match expandedEdgeEquiv.symm edge with
    | Sum.inl internal => ψ internal.1 internal.2
    | Sum.inr external => χ external

theorem expanded_portColor {m e : ℕ} (W : ClosedFourWiring m e)
    (χ : Fin e → ColorIndex) (ψ : Fin m → (Fin 7 → ColorIndex))
    (i : Fin m) (j : Fin 6) (p : Fin 3) :
    ClosedColorGraph.portColor (expandedCubicGraph W) (expandedColors χ ψ)
      (finProdFinEquiv (i,j)) p =
    sixVertexGraph.portColor (ψ i) (W.network.localColors χ i) j p := by
  unfold ClosedColorGraph.portColor expandedCubicGraph expandedColors
  simp only [Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.refl_apply,
    Equiv.symm_apply_apply, Prod.map_apply]
  unfold expandedPortEquiv OpenCubicGraph.portColor
  cases h : sixVertexGraph.incidence (j,p) with
  | inl edge =>
      simp [Equiv.prodAssoc, h]
  | inr boundary =>
      simp [Equiv.prodAssoc, h, ClosedFourWiring.network, TensorNetwork.localColors]

/-- A bijection between the decomposed color choices and all edge colorings
of the constructed cubic graph. Thus no coloring is omitted or duplicated. -/
def expandedColorsEquiv {m e : ℕ} :
    ((Fin e → ColorIndex) × (Fin m → Fin 7 → ColorIndex)) ≃
      (Fin (m*7+e) → ColorIndex) :=
  (Equiv.prodComm _ _).trans
  ((Equiv.prodCongr (Equiv.curry (Fin m) (Fin 7) ColorIndex).symm (Equiv.refl _)).trans
  ((Equiv.sumArrowEquivProdArrow (Fin m × Fin 7) (Fin e) ColorIndex).symm.trans
  (Equiv.arrowCongr expandedEdgeEquiv (Equiv.refl _))))

theorem expandedColorsEquiv_apply {m e : ℕ} (χ : Fin e → ColorIndex)
    (ψ : Fin m → Fin 7 → ColorIndex) :
    expandedColorsEquiv (χ,ψ) = expandedColors χ ψ := by
  funext edge
  change Sum.elim (fun q : Fin m × Fin 7 => ψ q.1 q.2) χ
    (expandedEdgeEquiv.symm edge) =
      (match expandedEdgeEquiv.symm edge with
       | Sum.inl internal => ψ internal.1 internal.2
       | Sum.inr external => χ external)
  cases expandedEdgeEquiv.symm edge <;> rfl

/-- The explicit substituted contraction is exactly evaluation of the
constructed closed cubic graph, by bijections of vertices and edge colors. -/
theorem expandedCubicGraph_evaluation {m e : ℕ} (W : ClosedFourWiring m e) :
    ClosedColorGraph.realEvaluation (expandedCubicGraph W) =
      substitutedEvaluation W.network := by
  classical
  unfold ClosedColorGraph.realEvaluation substitutedEvaluation
  rw [← expandedColorsEquiv.sum_comp
    (ClosedColorGraph.assignmentWeight (expandedCubicGraph W))]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro χ hχ
  apply Finset.sum_congr rfl
  intro ψ hψ
  rw [expandedColorsEquiv_apply]
  unfold ClosedColorGraph.assignmentWeight
  rw [← finProdFinEquiv.prod_comp (fun vertex => interpret (G
    (ClosedColorGraph.portColor (expandedCubicGraph W) (expandedColors χ ψ) vertex 0)
    (ClosedColorGraph.portColor (expandedCubicGraph W) (expandedColors χ ψ) vertex 1)
    (ClosedColorGraph.portColor (expandedCubicGraph W) (expandedColors χ ψ) vertex 2)))]
  rw [Fintype.prod_prod_type]
  simp only [expanded_portColor]

/-- Every Y site is realized by six ordinary cubic G vertices in an actual
closed graph, with the exact original external wiring. -/
theorem evaluate_Y_as_closed_cubic {m e : ℕ} (W : ClosedFourWiring m e) :
    W.network.evaluate (TensorNetwork.ofCurried (interpretTensor Y)) =
      ClosedColorGraph.realEvaluation (expandedCubicGraph W) := by
  rw [evaluate_Y_substitution, expandedCubicGraph_evaluation]

/-- The precise scale correction for an ordinary f-only cubic graph oracle.
The constructed graph has 6m vertices, and each G vertex equals 2f. -/
theorem evaluate_Y_as_f_cubic {m e : ℕ} (W : ClosedFourWiring m e) :
    ClosedColorGraph.fEvaluation (expandedCubicGraph W) =
      W.network.evaluate (TensorNetwork.ofCurried (interpretTensor Y)) / (2 : ℝ)^(m*6) := by
  rw [ClosedColorGraph.fEvaluation_eq_scaled_integer, evaluate_Y_as_closed_cubic,
    ClosedColorGraph.realEvaluation_eq_integer]

#print axioms ClosedFourWiring.network_isClosed
#print axioms expandedCubicGraph_evaluation
#print axioms evaluate_Y_as_closed_cubic
#print axioms evaluate_Y_as_f_cubic

#print axioms expandedCubicGraph
#print axioms expanded_portColor

#print axioms sixVertexGraph
#print axioms sixVertexGraph_evaluate
#print axioms Y_expanded
#print axioms sixVertexGraph_realizes_Y
#print axioms evaluate_Y_substitution

end Color
