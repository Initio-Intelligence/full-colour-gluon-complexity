import GluonHardness.ChainGadget
import GluonHardness.BipartiteGadget
import Mathlib.GroupTheory.Perm.Sign

/-!
Three edge labels are distinct from the eight SU(3) contraction indices.
The construction labels every external wire 2 and labels each local ladder's
six-cycle alternately 0,1, with its middle rung labeled 2.
-/
noncomputable section
namespace Color.EdgeColoredGadget
open scoped BigOperators
open Color.ChainGadget

/-- Internal edges are (w,z,u,v,e,g,h); g is the middle rung. -/
def internalLabel : Fin 7 → Fin 3 := ![1,1,0,0,1,2,0]

def localPortLabel (v : Fin 6) (p : Fin 3) : Fin 3 :=
  match sixVertexGraph.incidence (v,p) with
  | Sum.inl edge => internalLabel edge.1
  | Sum.inr _ => 2

/-- The map from original ports to edge labels. Every map is a cyclic
permutation, so the G tensor's local orientation is preserved. -/
def localPortPermutation (v : Fin 6) : Equiv.Perm (Fin 3) :=
  ![Equiv.swap 0 1 * Equiv.swap 0 2, Equiv.swap 0 1 * Equiv.swap 0 2,
    Equiv.refl _, Equiv.refl _,
    Equiv.swap 0 2 * Equiv.swap 0 1, Equiv.swap 0 2 * Equiv.swap 0 1] v

theorem localPortLabel_eq_permutation : ∀ v : Fin 6, ∀ p : Fin 3,
    localPortLabel v p = localPortPermutation v p := by decide +kernel

theorem localPortPermutation_sign (v : Fin 6) :
    Equiv.Perm.sign (localPortPermutation v) = 1 := by
  fin_cases v <;> norm_num [localPortPermutation, map_mul, Equiv.Perm.sign_swap'] <;> decide

/-- Proper means no two different ports of a vertex share an edge label. -/
def ProperEdgeColoring {v e : ℕ} (g : ClosedColorGraph.CubicGraph v e)
    (label : Fin e → Fin 3) : Prop :=
  ∀ vertex : Fin v, Function.Injective (fun p : Fin 3 => label (g.incidence (vertex,p)).1)

/-- Every original wire has label 2; local internal labels ignore the wiring. -/
def expandedEdgeLabel {m e : ℕ} (edge : Fin (m*7+e)) : Fin 3 :=
  match expandedEdgeEquiv.symm edge with
  | Sum.inl (_,localEdge) => internalLabel localEdge
  | Sum.inr _ => 2

def expandedPortPermutation {m : ℕ} (v : Fin (m*6)) : Equiv.Perm (Fin 3) :=
  localPortPermutation (finProdFinEquiv.symm v).2

theorem expanded_port_label {m e : ℕ} (W : ClosedFourWiring m e)
    (i : Fin m) (j : Fin 6) (p : Fin 3) :
    expandedEdgeLabel ((expandedCubicGraph W).incidence (finProdFinEquiv (i,j),p)).1 =
      localPortLabel j p := by
  unfold expandedCubicGraph expandedEdgeLabel
  simp only [Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.refl_apply,
    Equiv.symm_apply_apply, Prod.map_apply]
  unfold expandedPortEquiv localPortLabel
  cases h : sixVertexGraph.incidence (j,p) with
  | inl edge => simp [Equiv.prodAssoc, h]
  | inr boundary => simp [Equiv.prodAssoc, h]

/-- The explicit local permutation describes every actual expanded vertex. -/
theorem expanded_label_eq_permutation {m e : ℕ} (W : ClosedFourWiring m e)
    (v : Fin (m*6)) (p : Fin 3) :
    expandedEdgeLabel ((expandedCubicGraph W).incidence (v,p)).1 =
      expandedPortPermutation v p := by
  obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective v
  simpa [expandedPortPermutation] using
    (expanded_port_label W i j p).trans (localPortLabel_eq_permutation j p)

/-- An explicit proper three-edge coloring of every expanded cubic graph,
without a bipartiteness assumption or a matching theorem. -/
theorem expandedCubicGraph_proper {m e : ℕ} (W : ClosedFourWiring m e) :
    ProperEdgeColoring (expandedCubicGraph W) expandedEdgeLabel := by
  intro v p q h
  simp only [expanded_label_eq_permutation] at h
  exact (expandedPortPermutation v).injective h

theorem expandedPortPermutation_sign {m : ℕ} (v : Fin (m*6)) :
    Equiv.Perm.sign (expandedPortPermutation v) = 1 :=
  localPortPermutation_sign _

/-- Every local reorder sign is +1, hence their product is +1 as well. -/
theorem total_reorder_sign (m : ℕ) :
    (∏ v : Fin (m*6), Equiv.Perm.sign (expandedPortPermutation v)) = 1 := by
  simp [expandedPortPermutation_sign]

/-- The same coloring applies to all actual positive-length query graphs. -/
theorem queryGraph_proper {m e : ℕ} (W : ClosedFourWiring m e) (n : ℕ) :
    ProperEdgeColoring (queryGraph W n) expandedEdgeLabel :=
  expandedCubicGraph_proper (chainWiring W n)

/-- Exact cyclic invariance of the actual G table under the three reorderings.
The inverse permutation is used because the new ports are ordered by label. -/
theorem local_G_reorder : ∀ v : Fin 6, ∀ a b c : ColorIndex,
    G (![a,b,c] ((localPortPermutation v).symm 0))
      (![a,b,c] ((localPortPermutation v).symm 1))
      (![a,b,c] ((localPortPermutation v).symm 2)) = G a b c := by
  decide +kernel

theorem local_realG_reorder (v : Fin 6) (β : Fin 3 → ColorIndex) :
    interpret (G (β ((localPortPermutation v).symm 0))
      (β ((localPortPermutation v).symm 1)) (β ((localPortPermutation v).symm 2))) =
      interpret (G (β 0) (β 1) (β 2)) := by
  have hβ : ![β 0,β 1,β 2] = β := by
    funext p
    fin_cases p <;> rfl
  have h := local_G_reorder v (β 0) (β 1) (β 2)
  rw [hβ] at h
  rw [h]

/-- Change only the local port order, using the inverse label permutation. -/
def reorderPortsEquiv (m : ℕ) : (Fin (m*6) × Fin 3) ≃ (Fin (m*6) × Fin 3) where
  toFun q := (q.1,(expandedPortPermutation q.1).symm q.2)
  invFun q := (q.1,expandedPortPermutation q.1 q.2)
  left_inv := by rintro ⟨v,p⟩; simp
  right_inv := by rintro ⟨v,p⟩; simp

def colorOrderedGraph {m e : ℕ} (W : ClosedFourWiring m e) :
    ClosedColorGraph.CubicGraph (m*6) (m*7+e) where
  incidence := (reorderPortsEquiv m).trans (expandedCubicGraph W).incidence

/-- In the reordered graph, port p is incident to edge label p exactly. -/
theorem colorOrderedGraph_port_labels {m e : ℕ} (W : ClosedFourWiring m e)
    (v : Fin (m*6)) (p : Fin 3) :
    expandedEdgeLabel ((colorOrderedGraph W).incidence (v,p)).1 = p := by
  change expandedEdgeLabel ((expandedCubicGraph W).incidence
    (v,(expandedPortPermutation v).symm p)).1 = p
  rw [expanded_label_eq_permutation]
  exact (expandedPortPermutation v).apply_symm_apply p

theorem colorOrdered_vertex_weight {m e : ℕ} (W : ClosedFourWiring m e)
    (χ : Fin (m*7+e) → ColorIndex) (v : Fin (m*6)) :
    interpret (G (ClosedColorGraph.portColor (colorOrderedGraph W) χ v 0)
      (ClosedColorGraph.portColor (colorOrderedGraph W) χ v 1)
      (ClosedColorGraph.portColor (colorOrderedGraph W) χ v 2)) =
    interpret (G (ClosedColorGraph.portColor (expandedCubicGraph W) χ v 0)
      (ClosedColorGraph.portColor (expandedCubicGraph W) χ v 1)
      (ClosedColorGraph.portColor (expandedCubicGraph W) χ v 2)) := by
  exact local_realG_reorder (finProdFinEquiv.symm v).2
    (fun p => ClosedColorGraph.portColor (expandedCubicGraph W) χ v p)

/-- Every individual coloring's weight is preserved at every vertex. -/
theorem colorOrdered_assignmentWeight {m e : ℕ} (W : ClosedFourWiring m e)
    (χ : Fin (m*7+e) → ColorIndex) :
    ClosedColorGraph.assignmentWeight (colorOrderedGraph W) χ =
      ClosedColorGraph.assignmentWeight (expandedCubicGraph W) χ := by
  unfold ClosedColorGraph.assignmentWeight
  simp only [colorOrdered_vertex_weight]

theorem colorOrdered_realEvaluation {m e : ℕ} (W : ClosedFourWiring m e) :
    ClosedColorGraph.realEvaluation (colorOrderedGraph W) =
      ClosedColorGraph.realEvaluation (expandedCubicGraph W) := by
  simp only [ClosedColorGraph.realEvaluation, colorOrdered_assignmentWeight]

/-- The trace-word port convention can therefore be imposed without changing
the signed f contraction of any expanded graph, not only its square. -/
theorem colorOrdered_fEvaluation {m e : ℕ} (W : ClosedFourWiring m e) :
    ClosedColorGraph.fEvaluation (colorOrderedGraph W) =
      ClosedColorGraph.fEvaluation (expandedCubicGraph W) := by
  simp only [ClosedColorGraph.fEvaluation_eq_scaled_integer,
    ← ClosedColorGraph.realEvaluation_eq_integer, colorOrdered_realEvaluation]

def colorOrderedQueryGraph {m e : ℕ} (W : ClosedFourWiring m e) (n : ℕ) :=
  colorOrderedGraph (chainWiring W n)

theorem colorOrderedQuery_fEvaluation {m e : ℕ} (W : ClosedFourWiring m e) (n : ℕ) :
    ClosedColorGraph.fEvaluation (colorOrderedQueryGraph W n) =
      ClosedColorGraph.fEvaluation (queryGraph W n) :=
  colorOrdered_fEvaluation (chainWiring W n)

/-- Reordering ports leaves the vertex at either endpoint of every edge fixed. -/
theorem colorOrdered_endpoint_vertex {m e : ℕ} (W : ClosedFourWiring m e)
    (edge : Fin (m*7+e)) (side : Fin 2) :
    ((colorOrderedGraph W).incidence.symm (edge,side)).1 =
      ((expandedCubicGraph W).incidence.symm (edge,side)).1 := by
  rfl

theorem colorOrderedGraph_proper {m e : ℕ} (W : ClosedFourWiring m e) :
    ProperEdgeColoring (colorOrderedGraph W) expandedEdgeLabel := by
  intro v p q h
  simpa only [colorOrderedGraph_port_labels] using h

/-- The color-ordered query preserves the already-constructed bipartition. -/
theorem colorOrderedQuery_bipartite {m e : ℕ} (W : ClosedFourWiring m e)
    (hW : BipartiteGadget.DirectedWiring W) (n : ℕ) :
    BipartiteGadget.IsBipartite (colorOrderedQueryGraph W n) := by
  obtain ⟨c,hc⟩ := BipartiteGadget.queryGraph_bipartite W hW n
  refine ⟨c, ?_⟩
  intro edge
  simpa only [colorOrderedQueryGraph, colorOrdered_endpoint_vertex, queryGraph] using hc edge

#print axioms colorOrderedGraph_proper
#print axioms colorOrderedQuery_bipartite

#print axioms local_G_reorder
#print axioms colorOrderedGraph_port_labels
#print axioms colorOrdered_fEvaluation
#print axioms colorOrderedQuery_fEvaluation

#print axioms localPortLabel_eq_permutation
#print axioms localPortPermutation_sign
#print axioms expandedCubicGraph_proper
#print axioms total_reorder_sign
#print axioms queryGraph_proper
end Color.EdgeColoredGadget
