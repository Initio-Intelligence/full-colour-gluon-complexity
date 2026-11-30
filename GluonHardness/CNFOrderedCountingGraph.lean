import GluonHardness.CNFOrderedCounting

/-! Finite counts on the literal graph edge list, with no choices outside its
vertex interval counted. -/
noncomputable section
namespace SourceCountingReduction.CNFOrderedCountingGraph
open Cslib.Logic.PL CNFIndependentKernel CNFIndependentCounting CNFIndependentFormula
open CNFIndependentGraph

def extend {N : Nat} (s : Fin N → Bool) (v : Nat) : Bool :=
  if h : v<N then s ⟨v,h⟩ else false

@[simp] theorem extend_val {N : Nat} (s : Fin N → Bool) (v : Fin N) : extend s v.val=s v := by
  simp [extend,v.isLt]

abbrev Sets (N : Nat) (es : List EncodedCNFIndependent.Edge) (k : Nat) :=
  {s : Fin N → Bool // EdgeIndependent es (extend s) ∧ selectedCount N (extend s)=k}

instance setsFintype (N : Nat) (es : List EncodedCNFIndependent.Edge) (k : Nat) :
    Fintype (Sets N es k) := Fintype.ofFinite _

def count (N : Nat) (es : List EncodedCNFIndependent.Edge) (k : Nat) : Nat := Fintype.card (Sets N es k)

def selectionsEquiv (O : Nat) : (Fin (3*O) → Bool) ≃ (Vertex O → Bool) where
  toFun s v := s (number v)
  invFun s v := s ((numbering O).symm v)
  left_inv s := by funext v; exact congrArg s ((numbering O).apply_symm_apply v)
  right_inv s := by funext v; exact congrArg s ((numbering O).symm_apply_apply v)

theorem selectionsEquiv_eq (O : Nat) (s : Fin (3*O) → Bool) :
    selectionsEquiv O s=CNFIndependentGraph.selection (extend s) := by
  funext v
  exact (extend_val s (number v)).symm

variable {φ : CNF Nat} {table : List Nat} (C : CNFOrderedSemantics.Certificate φ table)

def saturatedEquiv : Sets (3*(occs φ).length) (EncodedOrderedCNF.graph (occs φ) table)
      ((occs φ).length+φ.length) ≃ Saturated (CNFOrderedSemantics.data C) :=
  Equiv.subtypeEquiv (selectionsEquiv (occs φ).length) (fun s=>by
    rw [selectionsEquiv_eq]
    exact and_congr (CNFOrderedSemantics.independent_iff C (extend s))
      (congrArg (fun n=>n=(occs φ).length+φ.length) (size_eq_count (extend s)).symm).to_iff)

theorem count_eq : count (3*(occs φ).length) (EncodedOrderedCNF.graph (occs φ) table)
    ((occs φ).length+φ.length)=Fintype.card (Saturated (CNFOrderedSemantics.data C)) :=
  Fintype.card_congr (saturatedEquiv C)

theorem compiled_count (ψ : CNF Nat) (hψ : ∀c∈ψ,c.length=3) {t : List Nat}
    (C : CNFOrderedSemantics.Certificate (ExactOneToOrdinarySAT.compile ψ) t) :
    count (EncodedOrderedCNF.compile (ExactOneToOrdinarySAT.compile ψ,t)).1
      (EncodedOrderedCNF.compile (ExactOneToOrdinarySAT.compile ψ,t)).2.1
      (EncodedOrderedCNF.compile (ExactOneToOrdinarySAT.compile ψ,t)).2.2 =
      2^ψ.length*ψ.oneModelCount :=
  (count_eq C).trans (CNFOrderedCounting.compiled_cardinality ψ hψ C)

theorem fromSAT_count (φ : CNF Nat) {t : List Nat}
    (C : CNFOrderedSemantics.Certificate (ExactOneToOrdinarySAT.fromSAT φ) t) :
    count (EncodedOrderedCNF.compile (ExactOneToOrdinarySAT.fromSAT φ,t)).1
      (EncodedOrderedCNF.compile (ExactOneToOrdinarySAT.fromSAT φ,t)).2.1
      (EncodedOrderedCNF.compile (ExactOneToOrdinarySAT.fromSAT φ,t)).2.2 =
      2^(SourceCountingReduction.compile φ).1.length*Cslib.Complexity.SharpSAT φ := by
  rw [←SourceCountingReduction.count_compile φ]
  exact compiled_count _ (fun c hc=>((SourceCountingReduction.syntax_compile φ).1 c hc).1) C

#print axioms fromSAT_count
end SourceCountingReduction.CNFOrderedCountingGraph
