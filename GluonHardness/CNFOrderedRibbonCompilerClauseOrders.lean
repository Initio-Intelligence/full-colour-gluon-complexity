import GluonHardness.CNFOrderedRibbonCompiler
import GluonHardness.ClauseRibbonIncidence
import GluonHardness.ClauseRibbonEuler

/-! The actual four-clause compiler's clause order and occurrence labels. -/
noncomputable section
namespace SourceCountingReduction.ClauseRibbon
open Cslib.Logic.PL CNFIndependentFormula CoalitionRibbonSplice CombinatorialMap.EdgeInsertion

variable {n : Nat} (l : Fin n → Fin 3 → Literal Nat) (reversed : Fin n → Bool)

def compiledClauseOrder : Equiv.Perm (Fin (occs (ExactOneToOrdinarySAT.compile (sourceClauses l))).length) :=
  ((compiledOccurrenceEquiv l reversed).symm.trans (clauseFan (globalClauseOrder reversed))).trans
    (compiledOccurrenceEquiv l reversed)

theorem compiledClauseOrder_step (d : (Fin n × Fin 3) × Fin 3) :
    compiledClauseOrder l reversed (compiledOccurrenceEquiv l reversed d)=
      compiledOccurrenceEquiv l reversed (clauseFan (globalClauseOrder reversed) d) := by
  simp [compiledClauseOrder]

theorem compiledOccurrence_clause (d : (Fin n × Fin 3) × Fin 3) :
    ((occs (ExactOneToOrdinarySAT.compile (sourceClauses l))).get
      (compiledOccurrenceEquiv l reversed d)).1=
        (finProdFinEquiv (globalClauseLabel reversed d)).val := by
  have h := compiled_occurrence_lookup l reversed d
  change (occs (ExactOneToOrdinarySAT.compile (sourceClauses l))).getD
    (compiledOccurrenceEquiv l reversed d).val (0,(0,false)) = _ at h
  rw [List.getD_eq_getElem _ _ (compiledOccurrenceEquiv l reversed d).isLt] at h
  have hh := congrArg Prod.fst h
  simpa only [List.get_eq_getElem,globalClauseLabel,finProdFinEquiv,Equiv.coe_fn_mk,
    Nat.mul_comm,Nat.add_comm] using hh

theorem compiledClauseOrder_sameCycle
    (o p : Fin (occs (ExactOneToOrdinarySAT.compile (sourceClauses l))).length) :
    (compiledClauseOrder l reversed).SameCycle o p ↔
      ((occs (ExactOneToOrdinarySAT.compile (sourceClauses l))).get o).1=
      ((occs (ExactOneToOrdinarySAT.compile (sourceClauses l))).get p).1 := by
  obtain ⟨d,rfl⟩ := (compiledOccurrenceEquiv l reversed).surjective o
  obtain ⟨e,rfl⟩ := (compiledOccurrenceEquiv l reversed).surjective p
  rw [←sameCycle_transport (compiledOccurrenceEquiv l reversed)
    (clauseFan (globalClauseOrder reversed)) (compiledClauseOrder l reversed)
    (fun d=>(compiledClauseOrder_step l reversed d).symm),globalClause_sameCycle_iff,
    compiledOccurrence_clause,compiledOccurrence_clause]
  exact (Fin.val_injective.comp finProdFinEquiv.injective).eq_iff.symm

theorem localClause_short (b : Bool) (d : Fin 3 × Fin 3) :
    (clauseFan (clauseNext b)) ((clauseFan (clauseNext b)) d)=d ∨
    (clauseFan (clauseNext b)) ((clauseFan (clauseNext b)) ((clauseFan (clauseNext b)) d))=d := by
  cases b <;> rcases d with ⟨p,j⟩ <;> fin_cases p <;> fin_cases j <;> decide +kernel

theorem globalClause_short (d : (Fin n × Fin 3) × Fin 3) :
    (clauseFan (globalClauseOrder reversed)) ((clauseFan (globalClauseOrder reversed)) d)=d ∨
    (clauseFan (globalClauseOrder reversed)) ((clauseFan (globalClauseOrder reversed))
      ((clauseFan (globalClauseOrder reversed)) d))=d := by
  rcases d with ⟨⟨c,p⟩,j⟩
  have h := localClause_short (reversed c) (p,j)
  rcases h with h|h
  · left
    rw [globalClause_step reversed c (p,j),
      globalClause_step reversed c ((clauseFan (clauseNext (reversed c))) (p,j))]
    exact congrArg (fun d : Fin 3 × Fin 3=>((c,d.1),d.2)) h
  · right
    rw [globalClause_step reversed c (p,j),
      globalClause_step reversed c ((clauseFan (clauseNext (reversed c))) (p,j)),
      globalClause_step reversed c ((clauseFan (clauseNext (reversed c))) ((clauseFan (clauseNext (reversed c))) (p,j)))]
    exact congrArg (fun d : Fin 3 × Fin 3=>((c,d.1),d.2)) h

theorem compiledClauseOrder_short
    (o : Fin (occs (ExactOneToOrdinarySAT.compile (sourceClauses l))).length) :
    compiledClauseOrder l reversed o=o ∨
    compiledClauseOrder l reversed (compiledClauseOrder l reversed o)=o ∨
    compiledClauseOrder l reversed (compiledClauseOrder l reversed (compiledClauseOrder l reversed o))=o := by
  obtain ⟨d,rfl⟩ := (compiledOccurrenceEquiv l reversed).surjective o
  rcases globalClause_short reversed d with h|h
  · right; left
    rw [compiledClauseOrder_step,compiledClauseOrder_step,h]
  · right; right
    rw [compiledClauseOrder_step,compiledClauseOrder_step,compiledClauseOrder_step,h]

#print axioms compiledClauseOrder_sameCycle
#print axioms compiledClauseOrder_short
end SourceCountingReduction.ClauseRibbon
