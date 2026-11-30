import GluonHardness.ClauseRibbonGlobalOccurrences
import GluonHardness.CNFOrderedSemantics

/-! Transport the actual source variable cycle through the literal clause
compiler, producing the supplied successor-table certificate used by the
ordered CNF-to-independent-set program. Drawing order is preserved by
conjugating the three-strand fan, not replaced by clause-list sorting. -/
noncomputable section
namespace SourceCountingReduction.ClauseRibbon
open Cslib.Logic.PL CNFIndependentFormula

/-- Read the actual first three literal positions of a source CNF. -/
def sourceLiterals (φ : CNF Nat) (c : Fin φ.length) (p : Fin 3) : Literal Nat :=
  (φ[c.val]).getD p.val (0,false)

theorem sourceClauses_sourceLiterals (φ : CNF Nat) (hφ : ∀c∈φ,c.length=3) :
    sourceClauses (sourceLiterals φ)=φ := by
  apply List.ext_getElem
  · simp [sourceClauses]
  · intro i hi hj
    simp only [sourceClauses,List.getElem_ofFn]
    change [(φ[i]).getD 0 (0,false),(φ[i]).getD 1 (0,false),
      (φ[i]).getD 2 (0,false)] = φ[i]
    obtain ⟨a,b,c,hc⟩ := List.length_eq_three.mp (hφ (φ[i]) (List.getElem_mem hj))
    rw [hc]
    rfl

theorem sourceClauses_lengths {n : Nat} (l : Fin n → Fin 3 → Literal Nat)
    (c : Clause Nat) (hc : c∈sourceClauses l) : c.length=3 := by
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hc
  rfl

theorem compiled_source_length {n : Nat} (l : Fin n → Fin 3 → Literal Nat) :
    (occs (ExactOneToOrdinarySAT.compile (sourceClauses l))).length=n*9 := by
  have h := compile_occurrence_length (sourceClauses l) (sourceClauses_lengths l)
  simpa only [sourceClauses,List.length_ofFn,Nat.mul_comm] using h

def compiledOccurrenceEquiv {n : Nat} (l : Fin n → Fin 3 → Literal Nat)
    (reversed : Fin n → Bool) :
    ((Fin n × Fin 3) × Fin 3) ≃
      Fin (occs (ExactOneToOrdinarySAT.compile (sourceClauses l))).length :=
  (expandedOccurrenceEnumeration reversed).trans (finCongr (compiled_source_length l).symm)

theorem compiledOccurrence_variable {n : Nat} (l : Fin n → Fin 3 → Literal Nat)
    (reversed : Fin n → Bool) (d : (Fin n × Fin 3) × Fin 3) :
    CNFOccurrenceCycles.varOf (occs (ExactOneToOrdinarySAT.compile (sourceClauses l)))
      (compiledOccurrenceEquiv l reversed d) = (l d.1.1 d.1.2).1 := by
  have h := compiled_occurrence_lookup l reversed d
  change (occs (ExactOneToOrdinarySAT.compile (sourceClauses l))).getD
    (compiledOccurrenceEquiv l reversed d).val (0,(0,false)) = _ at h
  rw [List.getD_eq_getElem _ _ (compiledOccurrenceEquiv l reversed d).isLt] at h
  have hv := congrArg (fun x : Nat × Literal Nat=>x.2.1) h
  change CNFOccurrenceCycles.varOf (occs (ExactOneToOrdinarySAT.compile (sourceClauses l)))
    (compiledOccurrenceEquiv l reversed d) = (expandedLiteral (l d.1.1) (d.1.2,d.2)).1 at hv
  by_cases hj : d.2=0
  · simpa [expandedLiteral,hj] using hv
  · simpa [expandedLiteral,ExactOneToOrdinarySAT.flip,hj] using hv

def compiledVariableOrder {n : Nat} (l : Fin n → Fin 3 → Literal Nat)
    (reversed : Fin n → Bool) (ν : Equiv.Perm (Fin n × Fin 3)) :
    Equiv.Perm (Fin (occs (ExactOneToOrdinarySAT.compile (sourceClauses l))).length) :=
  ((compiledOccurrenceEquiv l reversed).symm.trans (variableFan ν)).trans
    (compiledOccurrenceEquiv l reversed)

theorem compiledVariableOrder_step {n : Nat} (l : Fin n → Fin 3 → Literal Nat)
    (reversed : Fin n → Bool) (ν : Equiv.Perm (Fin n × Fin 3))
    (d : (Fin n × Fin 3) × Fin 3) :
    compiledVariableOrder l reversed ν (compiledOccurrenceEquiv l reversed d) =
      compiledOccurrenceEquiv l reversed (variableFan ν d) := by
  simp [compiledVariableOrder]

def compiledVariableTable {n : Nat} (l : Fin n → Fin 3 → Literal Nat)
    (reversed : Fin n → Bool) (ν : Equiv.Perm (Fin n × Fin 3)) : List Nat :=
  List.ofFn (fun o=>(compiledVariableOrder l reversed ν o).val)

/-- A genuine certificate for the actual compiler output and actual lookup
table. The only source-order premises are variable preservation and one cycle
per source variable; no planarity or output-order certificate is assumed. -/
def compiledVariableCertificate {n : Nat} (l : Fin n → Fin 3 → Literal Nat)
    (reversed : Fin n → Bool) (ν : Equiv.Perm (Fin n × Fin 3))
    (hvariable : ∀o,(l (ν o).1 (ν o).2).1=(l o.1 o.2).1)
    (hcycle : ∀o p,(l o.1 o.2).1=(l p.1 p.2).1 → ν.SameCycle o p) :
    CNFOrderedSemantics.Certificate (ExactOneToOrdinarySAT.compile (sourceClauses l))
      (compiledVariableTable l reversed ν) where
  length_eq := List.length_ofFn
  next := compiledVariableOrder l reversed ν
  lookup o := by
    simp only [compiledVariableTable,List.getD,List.getElem?_ofFn,dite_eq_left o.isLt,
      Option.getD_some,Fin.eta]
  variable_next o := by
    obtain ⟨d,rfl⟩ := (compiledOccurrenceEquiv l reversed).surjective o
    rw [compiledVariableOrder_step,compiledOccurrence_variable,compiledOccurrence_variable]
    exact variableFan_preserves_variable ν (fun o=>(l o.1 o.2).1) hvariable d
  same_variable_cycle o p := by
    obtain ⟨d,rfl⟩ := (compiledOccurrenceEquiv l reversed).surjective o
    obtain ⟨e,rfl⟩ := (compiledOccurrenceEquiv l reversed).surjective p
    rw [compiledOccurrence_variable,compiledOccurrence_variable]
    intro h
    apply sameCycle_map (variableFan ν) (compiledVariableOrder l reversed ν)
      (compiledOccurrenceEquiv l reversed) (fun d=>(compiledVariableOrder_step l reversed ν d).symm)
    exact variableFan_variable_cycle ν (fun o=>(l o.1 o.2).1) hcycle d e h

/-- The construction applies to any actual source CNF with three literals in
each clause, in particular the checked drawn exact-one SAT compiler output. -/
def sourceVariableCertificate (φ : CNF Nat) (hφ : ∀c∈φ,c.length=3)
    (reversed : Fin φ.length → Bool) (ν : Equiv.Perm (Fin φ.length × Fin 3))
    (hvariable : ∀o,(sourceLiterals φ (ν o).1 (ν o).2).1=
      (sourceLiterals φ o.1 o.2).1)
    (hcycle : ∀o p,(sourceLiterals φ o.1 o.2).1=(sourceLiterals φ p.1 p.2).1 →
      ν.SameCycle o p) :
    CNFOrderedSemantics.Certificate (ExactOneToOrdinarySAT.compile φ)
      (compiledVariableTable (sourceLiterals φ) reversed ν) := by
  simpa only [sourceClauses_sourceLiterals φ hφ] using
    compiledVariableCertificate (sourceLiterals φ) reversed ν hvariable hcycle

#print axioms compiledOccurrence_variable
#print axioms compiledVariableCertificate
#print axioms sourceClauses_sourceLiterals
#print axioms sourceVariableCertificate
end SourceCountingReduction.ClauseRibbon
