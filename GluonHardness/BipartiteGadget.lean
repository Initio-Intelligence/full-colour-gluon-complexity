import GluonHardness.ChainGadget

noncomputable section
namespace Color.BipartiteGadget
open Color.ChainGadget

/-- Inputs a,b have side false; outputs c,d have side true. -/
def boundarySide (p : Fin 4) : Bool := decide (2 ≤ p.val)

/-- The paper's local classes {1,4,5} and {2,3,6}, in zero-based indexing. -/
def ladderSide (v : Fin 6) : Bool := ![false,true,true,false,false,true] v

def DirectedWiring {m e : ℕ} (W : ClosedFourWiring m e) : Prop :=
  ∀ edge : Fin e,
    boundarySide (W.symm (edge,0)).2 ≠ boundarySide (W.symm (edge,1)).2

/-- A concrete two-coloring of vertices separates the two ends of every edge. -/
def IsBipartite {v e : ℕ} (g : ClosedColorGraph.CubicGraph v e) : Prop :=
  ∃ color : Fin v → Bool, ∀ edge : Fin e,
    color (g.incidence.symm (edge,0)).1 ≠ color (g.incidence.symm (edge,1)).1

theorem ladder_internal_opposite : ∀ edge : Fin 7,
    ladderSide (sixVertexGraph.incidence.symm (Sum.inl (edge,0))).1 ≠
      ladderSide (sixVertexGraph.incidence.symm (Sum.inl (edge,1))).1 := by
  decide +kernel

theorem ladder_boundary_side : ∀ p : Fin 4,
    ladderSide (sixVertexGraph.incidence.symm (Sum.inr p)).1 = boundarySide p := by
  decide +kernel

theorem chain_internal_opposite (n : ℕ) (edge : Fin n × Fin 2) :
    boundarySide ((chainIncidence n).symm (Sum.inl (edge,0))).2 ≠
      boundarySide ((chainIncidence n).symm (Sum.inl (edge,1))).2 := by
  rcases edge with ⟨t,leg⟩
  fin_cases leg <;> simp [chainIncidence, chainPortInv, boundarySide]

theorem chain_boundary_side (n : ℕ) (p : Fin 4) :
    boundarySide ((chainIncidence n).symm (Sum.inr p)).2 = boundarySide p := by
  fin_cases p <;> simp [chainIncidence, chainPortInv, boundarySide]

theorem chain_endpoint_side {m e : ℕ} (W : ClosedFourWiring m e) (n : ℕ)
    (edge : Fin (m*(n*2)+e)) (side : Fin 2) :
    boundarySide ((chainWiring W n).symm (edge,side)).2 =
      match (chainEdgeEquiv n).symm edge with
      | Sum.inl (_,localEdge) =>
          boundarySide ((chainIncidence n).symm (Sum.inl (localEdge,side))).2
      | Sum.inr external => boundarySide (W.symm (external,side)).2 := by
  unfold chainWiring chainGlobalPortEquiv
  cases h : (chainEdgeEquiv n).symm edge with
  | inl internal => simp [Equiv.prodAssoc, h]
  | inr external =>
      simp [Equiv.prodAssoc, h, chain_boundary_side]

/-- Every newly inserted chain wire joins an output port to an input port;
original wires retain the assumed direction condition. -/
theorem chainWiring_directed {m e : ℕ} (W : ClosedFourWiring m e)
    (hW : DirectedWiring W) (n : ℕ) : DirectedWiring (chainWiring W n) := by
  intro edge
  rw [chain_endpoint_side, chain_endpoint_side]
  cases h : (chainEdgeEquiv n).symm edge with
  | inl internal => exact chain_internal_opposite n internal.2
  | inr external => exact hW external

/-- The vertex side of an expanded cubic graph is its local ladder side. -/
def expandedVertexSide {m : ℕ} (vertex : Fin (m*6)) : Bool :=
  ladderSide (finProdFinEquiv.symm vertex).2

theorem cubic_endpoint_side {m e : ℕ} (W : ClosedFourWiring m e)
    (edge : Fin (m*7+e)) (side : Fin 2) :
    expandedVertexSide ((expandedCubicGraph W).incidence.symm (edge,side)).1 =
      match expandedEdgeEquiv.symm edge with
      | Sum.inl (_,localEdge) =>
          ladderSide (sixVertexGraph.incidence.symm (Sum.inl (localEdge,side))).1
      | Sum.inr external => boundarySide (W.symm (external,side)).2 := by
  unfold expandedVertexSide expandedCubicGraph expandedPortEquiv
  cases h : expandedEdgeEquiv.symm edge with
  | inl internal => simp [Equiv.prodAssoc, h]
  | inr external => simp [Equiv.prodAssoc, h, ladder_boundary_side]

/-- The actual six-vertex substitution preserves a directed closed wiring's
bipartition, including every fresh internal edge. -/
theorem expandedCubicGraph_bipartite {m e : ℕ} (W : ClosedFourWiring m e)
    (hW : DirectedWiring W) : IsBipartite (expandedCubicGraph W) := by
  refine ⟨expandedVertexSide, ?_⟩
  intro edge
  rw [cubic_endpoint_side, cubic_endpoint_side]
  cases h : expandedEdgeEquiv.symm edge with
  | inl internal => exact ladder_internal_opposite internal.2
  | inr external => exact hW external

/-- Every actual positive-length cubic query graph is bipartite under the
explicit input/output condition on the original four-port wiring. -/
theorem queryGraph_bipartite {m e : ℕ} (W : ClosedFourWiring m e)
    (hW : DirectedWiring W) (n : ℕ) : IsBipartite (queryGraph W n) := by
  exact expandedCubicGraph_bipartite (chainWiring W n) (chainWiring_directed W hW n)

#print axioms ladder_internal_opposite
#print axioms ladder_boundary_side
#print axioms chainWiring_directed
#print axioms expandedCubicGraph_bipartite
#print axioms queryGraph_bipartite
end Color.BipartiteGadget
