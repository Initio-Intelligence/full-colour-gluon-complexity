import GluonHardness.EncodedSourceOrdersCorrect
import GluonHardness.EncodedSourceRotation

/-! Unconditional executable source variable successors and independent clause
orientations for the actual drawn source emitted from unrestricted SAT. -/
namespace SourceCountingReduction.EncodedActualSourceOrders
open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM SATIncidenceRibbon

def compile (φ : CNF Nat) : List Nat × List Bool :=
  EncodedSourceOrders.compile (SourceCountingReduction.compile φ).1
    (EncodedSourceRotation.compile φ)

section Runtime
attribute [local irreducible] EncodedSourceOrders.compile EncodedSourceRotation.compile
  SourceCountingReduction.compile

theorem compile_polytime : ComputableInPolyTime compile encCNF
    (encPair (encList encUnary) (encList encBool)) :=
  EncodedSourceOrders.compile_polytime.comp
    (computableInPolyTime_compile.fst'.pair EncodedSourceRotation.compile_polytime)

end Runtime
attribute [local irreducible] EncodedSourceRotation.compile SourceCountingReduction.compile

theorem variableTable_length (φ : CNF Nat) :
    (compile φ).1.length=(SourceCountingReduction.compile φ).1.length*3 :=
  EncodedSourceOrders.variableTable_length _ _

theorem reversals_length (φ : CNF Nat) :
    (compile φ).2.length=(SourceCountingReduction.compile φ).1.length :=
  EncodedSourceOrders.reversals_length _ _

theorem variableTable_lookup (φ : CNF Nat)
    (o : Fin (SourceCountingReduction.compile φ).1.length × Fin 3) :
    (compile φ).1.getD (finProdFinEquiv o).val 0=
      (finProdFinEquiv (actualVariableOrder φ o)).val :=
  EncodedSourceOrders.variableTable_lookup _ (actualSource_lengths φ)
    (drawing_compile φ) (DrawingSATIncidence.compiledRibbon φ) _
    (EncodedSourceRotation.compile_lookup φ) o

theorem reversals_lookup (φ : CNF Nat)
    (c : Fin (SourceCountingReduction.compile φ).1.length) :
    (compile φ).2.getD c.val false=actualClauseReversed φ c :=
  EncodedSourceOrders.reversals_lookup _ (actualSource_lengths φ)
    (drawing_compile φ) (DrawingSATIncidence.compiledRibbon φ) _
    (EncodedSourceRotation.compile_lookup φ) c

theorem variableTable_eq (φ : CNF Nat) :
    (compile φ).1=List.ofFn (fun i : Fin ((SourceCountingReduction.compile φ).1.length*3)=>
      (finProdFinEquiv (actualVariableOrder φ (finProdFinEquiv.symm i))).val) :=
  EncodedSourceOrders.variableTable_eq _ (actualSource_lengths φ)
    (drawing_compile φ) (DrawingSATIncidence.compiledRibbon φ) _
    (EncodedSourceRotation.compile_lookup φ)

theorem reversals_eq (φ : CNF Nat) :
    (compile φ).2=List.ofFn (actualClauseReversed φ) :=
  EncodedSourceOrders.reversals_eq _ (actualSource_lengths φ)
    (drawing_compile φ) (DrawingSATIncidence.compiledRibbon φ) _
    (EncodedSourceRotation.compile_lookup φ)

#print axioms compile_polytime
#print axioms variableTable_lookup
#print axioms reversals_lookup
end SourceCountingReduction.EncodedActualSourceOrders
