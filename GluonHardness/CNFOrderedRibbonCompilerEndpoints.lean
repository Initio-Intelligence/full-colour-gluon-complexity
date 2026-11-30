import GluonHardness.CNFOrderedRibbonCompilerSelection
import GluonHardness.GraphRibbonTransport
import GluonHardness.CNFOrderedSemantics

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace SourceCountingReduction.CNFOrderedRibbonCompiler
open EncodedCNFIndependent CNFOrderedRibbon VariableSubdivision SubdivisionInterpolation

def edgeReverse {O : Nat} (θ : Equiv.Perm (Fin O)) (p : Fin O × Fin 4) : Bool :=
  decide (p.2=2 ∨ (p.2=3 ∧ θ p.1<p.1))

theorem edgeKey_endpoints (os : List Occurrence) (table : List Nat)
    (ν θ : Equiv.Perm (Fin os.length))
    (hn : ∀ o : Fin os.length,table.getD o.val 0=(ν o).val)
    (o : Fin os.length) (j : Fin 4) :
    decodeEdge os table (edgeKey θ (o,j))=
      if edgeReverse θ (o,j) then
        ((graph ν θ (fun x=>(os.get x).2.2)).right (finProdFinEquiv (o,j)) |>.val,
         (graph ν θ (fun x=>(os.get x).2.2)).left (finProdFinEquiv (o,j)) |>.val)
      else
        ((graph ν θ (fun x=>(os.get x).2.2)).left (finProdFinEquiv (o,j)) |>.val,
         (graph ν θ (fun x=>(os.get x).2.2)).right (finProdFinEquiv (o,j)) |>.val) := by
  have hj : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  rcases hj with rfl|rfl|rfl|rfl
  · rw [edgeKey_base θ o 0 (by decide),
      (graph_pair ν θ (fun x=>(os.get x).2.2) o).1,
      (graph_pair ν θ (fun x=>(os.get x).2.2) o).2]
    simp [decodeEdge,pairEdge,edgeReverse,finProdFinEquiv,Nat.mul_comm,Nat.add_comm]
  · rw [edgeKey_base θ o 1 (by decide),
      (graph_cycle ν θ (fun x=>(os.get x).2.2) o).1,
      (graph_cycle ν θ (fun x=>(os.get x).2.2) o).2]
    have hd : decodeEdge os table (o.val,1)=(3*o.val+1,3*(ν o).val) := by
      change (3*o.val+1,3*table.getD o.val 0)=_
      rw [hn]
    simp only [Fin.val_one]
    rw [hd]
    simp [edgeReverse,finProdFinEquiv,Nat.mul_comm,Nat.add_comm]
  · rw [edgeKey_base θ o 2 (by decide)]
    simp only [decodeEdge,Fin.val_two,ite_true]
    rw [(graph_literal ν θ (fun x=>(os.get x).2.2) o).1,
      (graph_literal ν θ (fun x=>(os.get x).2.2) o).2]
    cases hs : (os.get o).2.2 <;>
      simp [edgeReverse,literalEdge,←List.get_eq_getElem,
        hs,finProdFinEquiv,Nat.mul_comm,Nat.add_comm]
  · rw [edgeKey_clause,decodeEdge_clique,
      (graph_clause ν θ (fun x=>(os.get x).2.2) o).1,
      (graph_clause ν θ (fun x=>(os.get x).2.2) o).2]
    by_cases h : θ o<o
    · simp [edgeReverse,h,Nat.min_eq_right (show (θ o).val≤o.val from h.le),
        Nat.max_eq_left (show (θ o).val≤o.val from h.le),finProdFinEquiv,Nat.mul_comm,Nat.add_comm]
    · have hh : o.val≤(θ o).val := by omega
      simp [edgeReverse,h,Nat.min_eq_left hh,Nat.max_eq_right hh,finProdFinEquiv,Nat.mul_comm,Nat.add_comm]

theorem compiler_edge_bounds (os : List Occurrence) (table : List Nat)
    (ν : Equiv.Perm (Fin os.length))
    (hn : ∀ o : Fin os.length,table.getD o.val 0=(ν o).val)
    (e : Edge) (he : e∈EncodedOrderedCNF.graph os table) :
    e.1<os.length*3 ∧ e.2<os.length*3 := by
  obtain ⟨o,ho,he⟩ := (CNFOrderedSemantics.mem_graph os table e).mp he
  rcases he with rfl|rfl|rfl|⟨p,hp,hop,hc,rfl⟩
  · dsimp [pairEdge]; omega
  · have h := (ν ⟨o,ho⟩).isLt
    have hh := hn ⟨o,ho⟩
    dsimp [EncodedOrderedCNF.cycleEdge]; dsimp at hh; rw [hh]; omega
  · dsimp [literalEdge]; split_ifs <;> omega
  · dsimp; omega

/-- The endpoints are the literal executed list entries, with only their bounds packaged. -/
def compilerGraph (os : List Occurrence) (table : List Nat)
    (ν : Equiv.Perm (Fin os.length))
    (hn : ∀ o : Fin os.length,table.getD o.val 0=(ν o).val) :
    EdgeList (os.length*3) (EncodedOrderedCNF.graph os table).length where
  left i := ⟨((EncodedOrderedCNF.graph os table).get i).1,
    (compiler_edge_bounds os table ν hn _ (List.get_mem _ _)).1⟩
  right i := ⟨((EncodedOrderedCNF.graph os table).get i).2,
    (compiler_edge_bounds os table ν hn _ (List.get_mem _ _)).2⟩

#print axioms edgeKey_endpoints
#print axioms compilerGraph
end SourceCountingReduction.CNFOrderedRibbonCompiler
