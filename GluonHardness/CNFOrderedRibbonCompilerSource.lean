import GluonHardness.CNFOrderedRibbonCompilerClauseEuler

/-! Compose literal exact-one clause substitution, genuine variable successor
certificates, proved incidence Euler preservation, and the unchanged ordered-CNF
compiler. The source rotation is the only genus-zero premise. -/
noncomputable section
namespace SourceCountingReduction.ClauseRibbon
open Cslib.Logic.PL CNFIndependentFormula CoalitionRibbonSplice CombinatorialMap.EdgeInsertion
open VariableSubdivision CNFOrderedRibbonCompiler

def compiledSourceOutput {n : Nat} (l : Fin n → Fin 3 → Literal Nat)
    (reversed : Fin n → Bool) (ν : Equiv.Perm (Fin n × Fin 3))
    (hvariable : ∀o,(l (ν o).1 (ν o).2).1=(l o.1 o.2).1)
    (hcycle : ∀o p,(l o.1 o.2).1=(l p.1 p.2).1 → ν.SameCycle o p)
    (hsource : (orbitCount (incidenceRotation ν (globalClauseOrder reversed)) : Int)-
      Fintype.card (Fin n × Fin 3)+orbitCount (face ν (globalClauseOrder reversed))=
        2*Fintype.card (PairComponents (incidenceRotation ν (globalClauseOrder reversed)) flip)) :
    Σ C : CNFOrderedSemantics.Certificate (ExactOneToOrdinarySAT.compile (sourceClauses l))
        (compiledVariableTable l reversed ν),
      GraphRibbon (compilerGraph (occs (ExactOneToOrdinarySAT.compile (sourceClauses l)))
        (compiledVariableTable l reversed ν) C.next C.lookup) :=
  ⟨compiledVariableCertificate l reversed ν hvariable hcycle,
    compilerRibbonOfIncidence
      (occs (ExactOneToOrdinarySAT.compile (sourceClauses l)))
      (compiledVariableTable l reversed ν) (compiledVariableOrder l reversed ν)
      (compiledClauseOrder l reversed)
      (compiledVariableCertificate l reversed ν hvariable hcycle).lookup
      (compiledClauseOrder_sameCycle l reversed) (compiledClauseOrder_short l reversed)
      (compiled_incidence_euler l reversed ν hsource)⟩

/-- The interface for a drawing-derived source rotation: any actual three-literal
CNF, its genuine variable rotation, independently oriented clause rotations,
variable-cycle semantics, and source incidence Euler. The output includes both
the actual successor-table certificate and a ribbon of the actual executed
ordinary-SAT-to-independent-set edge list. -/
def sourceCompilerOutput (φ : CNF Nat) (hφ : ∀c∈φ,c.length=3)
    (reversed : Fin φ.length → Bool) (ν : Equiv.Perm (Fin φ.length × Fin 3))
    (hvariable : ∀o,(sourceLiterals φ (ν o).1 (ν o).2).1=(sourceLiterals φ o.1 o.2).1)
    (hcycle : ∀o p,(sourceLiterals φ o.1 o.2).1=(sourceLiterals φ p.1 p.2).1 → ν.SameCycle o p)
    (hsource : (orbitCount (incidenceRotation ν (globalClauseOrder reversed)) : Int)-
      Fintype.card (Fin φ.length × Fin 3)+orbitCount (face ν (globalClauseOrder reversed))=
        2*Fintype.card (PairComponents (incidenceRotation ν (globalClauseOrder reversed)) flip)) :
    Σ C : CNFOrderedSemantics.Certificate (ExactOneToOrdinarySAT.compile φ)
        (compiledVariableTable (sourceLiterals φ) reversed ν),
      GraphRibbon (compilerGraph (occs (ExactOneToOrdinarySAT.compile φ))
        (compiledVariableTable (sourceLiterals φ) reversed ν) C.next C.lookup) := by
  let P : CNF Nat → Type := fun ψ=>
    Σ C : CNFOrderedSemantics.Certificate (ExactOneToOrdinarySAT.compile ψ)
        (compiledVariableTable (sourceLiterals φ) reversed ν),
      GraphRibbon (compilerGraph (occs (ExactOneToOrdinarySAT.compile ψ))
        (compiledVariableTable (sourceLiterals φ) reversed ν) C.next C.lookup)
  exact cast (congrArg P (sourceClauses_sourceLiterals φ hφ))
    (compiledSourceOutput (sourceLiterals φ) reversed ν hvariable hcycle hsource)

#print axioms compiledSourceOutput
#print axioms sourceCompilerOutput
end SourceCountingReduction.ClauseRibbon
