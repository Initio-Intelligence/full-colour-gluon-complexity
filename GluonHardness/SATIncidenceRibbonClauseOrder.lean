import GluonHardness.SATIncidenceRibbonExtraction

/-! Every extracted clause vertex has its actual three occurrence darts in one
cycle. This determines one of the two local cyclic orientations independently. -/
noncomputable section
namespace SourceCountingReduction.SATIncidenceRibbon
open Cslib.Logic.PL Cslib.Complexity ClauseRibbon CoalitionRibbonSplice
open VariableSubdivision SubdivisionInterpolation CombinatorialMap.EdgeInsertion

variable (φ : CNF Nat) (hφ : ∀c∈φ,c.length=3)
  {d : Graph.OrthogonalDrawing} (hd : Graph.IsPlanarOrthogonalDrawing (SAT.incidenceGraph φ) d)
  (R : GraphRibbon (DrawingSourceSubdivision.sourceGraph hd))

def swappedClauseOrder : Equiv.Perm (Fin 3 × Fin φ.length) :=
  (((Equiv.prodComm (Fin 3) (Fin φ.length)).trans (clauseOrder φ hφ hd R)).trans
    (Equiv.prodComm (Fin φ.length) (Fin 3)))

theorem swapped_preserves (a : Fin 3 × Fin φ.length) :
    (swappedClauseOrder φ hφ hd R a).2=a.2 := clause_preserves φ hφ hd R (a.2,a.1)

def localOrder (c : Fin φ.length) : Equiv.Perm (Fin 3) :=
  restrictSnd (swappedClauseOrder φ hφ hd R) (swapped_preserves φ hφ hd R) c

theorem localOrder_step (c : Fin φ.length) (p : Fin 3) :
    clauseOrder φ hφ hd R (c,p)=(c,localOrder φ hφ hd R c p) := by
  apply Prod.ext
  · exact clause_preserves φ hφ hd R (c,p)
  · rfl

theorem localOrder_not_fixed (c : Fin φ.length) (p : Fin 3) :
    localOrder φ hφ hd R c p≠p := by
  intro h
  have he : clauseOrder φ hφ hd R (c,p)=(c,p) := by rw [localOrder_step,h]
  obtain ⟨q,hq⟩ := exists_ne p
  have hc := (clause_sameCycle φ hφ hd R (c,p) (c,q)).mpr rfl
  exact hq (congrArg Prod.snd (hc.eq_of_left he)).symm

def clauseReversed (c : Fin φ.length) : Bool :=
  (threeCycle_orientation (localOrder φ hφ hd R c) (localOrder_not_fixed φ hφ hd R c)).choose

theorem localOrder_eq (c : Fin φ.length) :
    localOrder φ hφ hd R c=clauseNext (clauseReversed φ hφ hd R c) :=
  (threeCycle_orientation (localOrder φ hφ hd R c) (localOrder_not_fixed φ hφ hd R c)).choose_spec

theorem clauseOrder_eq_global :
    clauseOrder φ hφ hd R=globalClauseOrder (clauseReversed φ hφ hd R) := by
  apply Equiv.ext
  rintro ⟨c,p⟩
  rw [localOrder_step,localOrder_eq]
  rfl

theorem source_order_euler :
    (orbitCount (incidenceRotation (variableOrder φ hφ hd R)
      (globalClauseOrder (clauseReversed φ hφ hd R))) : Int)-
      Fintype.card (Fin φ.length × Fin 3)+
      orbitCount (face (variableOrder φ hφ hd R) (globalClauseOrder (clauseReversed φ hφ hd R)))=
      2*Fintype.card (PairComponents
        (incidenceRotation (variableOrder φ hφ hd R) (globalClauseOrder (clauseReversed φ hφ hd R)))
        ClauseRibbon.flip) := by
  rw [←clauseOrder_eq_global]
  exact source_euler φ hφ hd R

/-- Derive the exact compiler source interface from the actual source ribbon.
The variable/clause permutations and the Euler equation are outputs. -/
def compilerOutput :
    Σ C : CNFOrderedSemantics.Certificate (ExactOneToOrdinarySAT.compile φ)
        (compiledVariableTable (sourceLiterals φ) (clauseReversed φ hφ hd R) (variableOrder φ hφ hd R)),
      GraphRibbon (CNFOrderedRibbonCompiler.compilerGraph (CNFIndependentFormula.occs (ExactOneToOrdinarySAT.compile φ))
        (compiledVariableTable (sourceLiterals φ) (clauseReversed φ hφ hd R) (variableOrder φ hφ hd R)) C.next C.lookup) :=
  sourceCompilerOutput φ hφ (clauseReversed φ hφ hd R) (variableOrder φ hφ hd R)
    (variable_preserves φ hφ hd R) (fun o p=>(variable_sameCycle φ hφ hd R o p).mpr)
    (source_order_euler φ hφ hd R)

#print axioms clauseOrder_eq_global
#print axioms source_order_euler
#print axioms compilerOutput
end SourceCountingReduction.SATIncidenceRibbon
