import GluonHardness.ClauseRibbonVertices
import GluonHardness.EncodedCNFIndependent

/-! The three-strand edge expansion uses exactly the nine literal occurrences
of the executable exact-one clause compiler, in either local orientation.
The enumeration remembers occurrence positions even when variable names repeat. -/
noncomputable section
namespace SourceCountingReduction.ClauseRibbon
open Cslib.Logic.PL

def clauseNext (reversed : Bool) : Equiv.Perm (Fin 3) where
  toFun := if reversed then ![2,0,1] else ![1,2,0]
  invFun := if reversed then ![1,2,0] else ![2,0,1]
  left_inv := by cases reversed <;> decide +kernel
  right_inv := by cases reversed <;> decide +kernel

/-- Convert a source literal position and strand into the compiler's local
occurrence index: first the three positive-clause positions, then AB, BC, CA. -/
def clauseEdgeEnumeration (reversed : Bool) : (Fin 3 × Fin 3) ≃ Fin 9 where
  toFun d := if reversed then
    (![0,3,8,1,5,4,2,7,6] : Fin 9 → Fin 9) (finProdFinEquiv d) else
    (![0,8,3,1,4,5,2,6,7] : Fin 9 → Fin 9) (finProdFinEquiv d)
  invFun i := finProdFinEquiv.symm (if reversed then
    (![0,3,6,1,5,4,8,7,2] : Fin 9 → Fin 9) i else
    (![0,3,6,2,4,5,7,8,1] : Fin 9 → Fin 9) i)
  left_inv := by cases reversed <;> decide +kernel
  right_inv := by cases reversed <;> decide +kernel

def expandedLiteral (l : Fin 3 → Literal Nat) (d : Fin 3 × Fin 3) : Literal Nat :=
  if d.2=0 then l d.1 else ExactOneToOrdinarySAT.flip (l d.1)

def expandedClause (reversed : Bool) (d : Fin 3 × Fin 3) : Fin 4 :=
  if d.2=0 then 0 else if reversed then
    (if d.2=1 then ![1,2,3] d.1 else ![3,1,2] d.1) else
    (if d.2=1 then ![3,1,2] d.1 else ![1,2,3] d.1)

/-- Exact signed-literal and clause-number correspondence, with no distinctness
assumption on the input variables and no uniform clause orientation premise. -/
theorem occurrence_lookup (reversed : Bool) (l : Fin 3 → Literal Nat)
    (d : Fin 3 × Fin 3) :
    (EncodedCNFIndependent.occurrences
      (ExactOneToOrdinarySAT.clause [l 0,l 1,l 2])).getD
        (clauseEdgeEnumeration reversed d).val (0,(0,false)) =
      ((expandedClause reversed d).val, expandedLiteral l d) := by
  rcases d with ⟨p,j⟩
  cases reversed <;> fin_cases p <;> fin_cases j <;> rfl

theorem expandedClause_step (reversed : Bool) (d : Fin 3 × Fin 3) :
    expandedClause reversed (clauseFan (clauseNext reversed) d) =
      expandedClause reversed d := by
  cases reversed <;> rcases d with ⟨p,j⟩ <;> fin_cases p <;> fin_cases j <;>
    decide +kernel

theorem variableFan_sameCycle_iff {O : Type*} [Fintype O] [DecidableEq O]
    (ν : Equiv.Perm O) (d e : O × Fin 3) :
    (variableFan ν).SameCycle d e ↔ ν.SameCycle d.1 e.1 := by
  constructor
  · intro h
    apply Quotient.exact (s:=Equiv.Perm.SameCycle.setoid ν)
    exact congrArg (variableFanEquiv ν) (Quotient.sound h)
  · intro h
    apply Quotient.exact (s:=Equiv.Perm.SameCycle.setoid (variableFan ν))
    apply (variableFanEquiv ν).injective
    exact Quotient.sound h

/-- The expanded varLabel order meets the variable-cycle condition used by the
supplied-order CNF compiler whenever the source order does. -/
theorem variableFan_variable_cycle {O V : Type*} [Fintype O] [DecidableEq O]
    (ν : Equiv.Perm O) (varLabel : O → V)
    (hcycle : ∀ o p, varLabel o=varLabel p → ν.SameCycle o p)
    (d e : O × Fin 3) (h : varLabel d.1=varLabel e.1) :
    (variableFan ν).SameCycle d e :=
  (variableFan_sameCycle_iff ν d e).mpr (hcycle d.1 e.1 h)

theorem variableFan_preserves_variable {O V : Type*} (ν : Equiv.Perm O)
    (varLabel : O → V) (h : ∀o,varLabel (ν o)=varLabel o) (d : O × Fin 3) :
    varLabel (variableFan ν d).1=varLabel d.1 := by
  rcases d with ⟨o,j⟩
  fin_cases j <;> simp [variableFan,h]

#print axioms occurrence_lookup
#print axioms expandedClause_step
#print axioms variableFan_sameCycle_iff
#print axioms variableFan_variable_cycle
#print axioms variableFan_preserves_variable
end SourceCountingReduction.ClauseRibbon
