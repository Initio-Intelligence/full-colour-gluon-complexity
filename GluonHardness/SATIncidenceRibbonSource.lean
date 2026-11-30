import GluonHardness.SATIncidenceRibbonClauseOrder
import GluonHardness.DrawingSATIncidence

/-! Unconditional mathematical source-order and compiler-ribbon construction for
the actual drawn exact-one source emitted from SAT. Efficient production of its
chosen order table is not claimed by this noncomputable construction. -/
noncomputable section
namespace SourceCountingReduction.SATIncidenceRibbon
open Cslib.Logic.PL Cslib.Complexity ClauseRibbon VariableSubdivision

/-- Every actual emitted source clause has exactly three literal positions. -/
theorem actualSource_lengths (φ : CNF Nat) :
    ∀c∈(SourceCountingReduction.compile φ).1,c.length=3 :=
  fun c hc=>((syntax_compile φ).1 c hc).1

def actualVariableOrder (φ : CNF Nat) :
    Equiv.Perm (Fin (SourceCountingReduction.compile φ).1.length × Fin 3) :=
  variableOrder (SourceCountingReduction.compile φ).1 (actualSource_lengths φ)
    (drawing_compile φ) (DrawingSATIncidence.compiledRibbon φ)

def actualClauseReversed (φ : CNF Nat) : Fin (SourceCountingReduction.compile φ).1.length → Bool :=
  clauseReversed (SourceCountingReduction.compile φ).1 (actualSource_lengths φ)
    (drawing_compile φ) (DrawingSATIncidence.compiledRibbon φ)

def actualVariableTable (φ : CNF Nat) : List Nat :=
  compiledVariableTable (sourceLiterals (SourceCountingReduction.compile φ).1)
    (actualClauseReversed φ) (actualVariableOrder φ)

/-- The original SAT input now determines a successor certificate and a ribbon
for the literal ordered-CNF compiler graph after the actual exact-one source
and actual ordinary-CNF clause compiler. There is no source or output Euler,
planarity, rotation, or graph-isomorphism premise. -/
def actualCompilerOutput (φ : CNF Nat) :
    Σ C : CNFOrderedSemantics.Certificate
        (ExactOneToOrdinarySAT.compile (SourceCountingReduction.compile φ).1) (actualVariableTable φ),
      GraphRibbon (CNFOrderedRibbonCompiler.compilerGraph
        (CNFIndependentFormula.occs (ExactOneToOrdinarySAT.compile (SourceCountingReduction.compile φ).1))
        (actualVariableTable φ) C.next C.lookup) :=
  compilerOutput (SourceCountingReduction.compile φ).1 (actualSource_lengths φ)
    (drawing_compile φ) (DrawingSATIncidence.compiledRibbon φ)

#print axioms actualVariableOrder
#print axioms actualCompilerOutput
end SourceCountingReduction.SATIncidenceRibbon
