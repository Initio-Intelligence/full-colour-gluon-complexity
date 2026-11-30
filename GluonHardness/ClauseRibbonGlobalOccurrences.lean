import GluonHardness.ClauseRibbonCompiler

/-! Literal global enumeration of the compiler's occurrences by source clause,
source literal position, and strand, with independently chosen clause reversal. -/
namespace SourceCountingReduction.ClauseRibbon
open Cslib.Logic.PL

def clauseOccurrenceFn (l : Fin 3 → Literal Nat) : Fin 9 → Nat × Literal Nat :=
  ![(0,l 0),(0,l 1),(0,l 2),
    (1,ExactOneToOrdinarySAT.flip (l 0)),(1,ExactOneToOrdinarySAT.flip (l 1)),
    (2,ExactOneToOrdinarySAT.flip (l 1)),(2,ExactOneToOrdinarySAT.flip (l 2)),
    (3,ExactOneToOrdinarySAT.flip (l 2)),(3,ExactOneToOrdinarySAT.flip (l 0))]

theorem clause_occurrences_ofFn (l : Fin 3 → Literal Nat) :
    EncodedCNFIndependent.occurrences (ExactOneToOrdinarySAT.clause [l 0,l 1,l 2]) =
      List.ofFn (clauseOccurrenceFn l) := rfl

theorem clauseOccurrenceFn_enumeration (reversed : Bool) (l : Fin 3 → Literal Nat)
    (d : Fin 3 × Fin 3) :
    clauseOccurrenceFn l (clauseEdgeEnumeration reversed d) =
      ((expandedClause reversed d).val,expandedLiteral l d) := by
  rcases d with ⟨p,j⟩
  cases reversed <;> fin_cases p <;> fin_cases j <;> rfl

def sourceClauses {n : Nat} (l : Fin n → Fin 3 → Literal Nat) : CNF Nat :=
  List.ofFn (fun c=>[l c 0,l c 1,l c 2])

theorem compile_sourceClauses_occurrences {n : Nat} (l : Fin n → Fin 3 → Literal Nat) :
    EncodedCNFIndependent.occurrences (ExactOneToOrdinarySAT.compile (sourceClauses l)) =
      (List.ofFn (fun c : Fin n=>List.ofFn (fun k : Fin 9=>
        (4*c.val+(clauseOccurrenceFn (l c) k).1,(clauseOccurrenceFn (l c) k).2)))).flatten := by
  rw [compile_occurrences]
  simp only [sourceClauses,List.map_ofFn,Function.comp_def,clause_occurrences_ofFn,
    indexedOccurrences_ofFn,List.map_flatten,List.map_ofFn]

def expandedOccurrenceEnumeration {n : Nat} (reversed : Fin n → Bool) :
    ((Fin n × Fin 3) × Fin 3) ≃ Fin (n*9) :=
  ((Equiv.prodAssoc (Fin n) (Fin 3) (Fin 3)).trans
    (Equiv.prodCongrRight (fun c=>clauseEdgeEnumeration (reversed c)))).trans finProdFinEquiv

/-- Exact lookup in the real global compiler, including signs and clause IDs. -/
theorem compiled_occurrence_lookup {n : Nat} (l : Fin n → Fin 3 → Literal Nat)
    (reversed : Fin n → Bool) (d : (Fin n × Fin 3) × Fin 3) :
    (EncodedCNFIndependent.occurrences (ExactOneToOrdinarySAT.compile (sourceClauses l))).getD
      (expandedOccurrenceEnumeration reversed d).val (0,(0,false)) =
      (4*d.1.1.val+(expandedClause (reversed d.1.1) (d.1.2,d.2)).val,
        expandedLiteral (l d.1.1) (d.1.2,d.2)) := by
  rcases d with ⟨⟨c,p⟩,j⟩
  rw [compile_sourceClauses_occurrences]
  change ((List.ofFn (fun c : Fin n=>List.ofFn (fun k : Fin 9=>
    (4*c.val+(clauseOccurrenceFn (l c) k).1,(clauseOccurrenceFn (l c) k).2)))).flatten).getD
      ((clauseEdgeEnumeration (reversed c) (p,j)).val+9*c.val) (0,(0,false)) = _
  rw [show (clauseEdgeEnumeration (reversed c) (p,j)).val+9*c.val =
    c.val*9+(clauseEdgeEnumeration (reversed c) (p,j)).val by omega]
  rw [flatten_ofFn_lookup,clauseOccurrenceFn_enumeration]

#print axioms clause_occurrences_ofFn
#print axioms compile_sourceClauses_occurrences
#print axioms expandedOccurrenceEnumeration
#print axioms compiled_occurrence_lookup
end SourceCountingReduction.ClauseRibbon
