import GluonHardness.EncodedSATPhysicalInput
import GluonHardness.EncodedCNFRibbonCorrect
import GluonHardness.SATPlanarCubicSource

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace SourceCountingReduction.EncodedSATPhysicalInput
open Cslib.Logic.PL CNFIndependentFormula ClauseRibbon CNFOrderedRibbonCompiler
open Color.MedialNetwork VariableSubdivision SubdivisionInterpolation CoalitionRibbonSplice
open CombinatorialMap.EdgeInsertion

theorem variable_table_eq {n : Nat} (l : Fin n → Fin 3 → Literal Nat)
    (β : Fin n → Bool) (ν : Equiv.Perm (Fin n × Fin 3))
    (source : List Nat) (reversed : List Bool) (hlen : reversed.length=n)
    (hr : ∀c : Fin n,reversed.getD c.val false=β c)
    (ht : ∀o,source.getD (finProdFinEquiv o).val 0=(finProdFinEquiv (ν o)).val) :
    EncodedClauseRibbon.compile source reversed=compiledVariableTable l β ν := by
  subst n
  have hb : (fun c : Fin reversed.length=>reversed.getD c.val false)=β := funext hr
  simpa only [hb] using EncodedClauseRibbon.compile_eq source reversed l ν ht

theorem clause_table_lookup {n : Nat} (l : Fin n → Fin 3 → Literal Nat)
    (β : Fin n → Bool) (reversed : List Bool) (hlen : reversed.length=n)
    (hr : ∀c : Fin n,reversed.getD c.val false=β c)
    (i : Fin (occs (ExactOneToOrdinarySAT.compile (sourceClauses l))).length) :
    (EncodedClauseOrder.compile reversed).getD i.val 0=(compiledClauseOrder l β i).val := by
  subst n
  have hb : (fun c : Fin reversed.length=>reversed.getD c.val false)=β := funext hr
  simpa only [hb] using EncodedClauseOrder.compiledClauseOrder_lookup reversed l i

def Output (ψ : CNF Nat) (table : List Nat) :=
  Σ C : CNFOrderedSemantics.Certificate (ExactOneToOrdinarySAT.compile ψ) table,
    GraphRibbon (compilerGraph (occs (ExactOneToOrdinarySAT.compile ψ)) table C.next C.lookup)

def OutputLookup (ψ : CNF Nat) (table rotation : List Nat) (O : Output ψ table) : Prop :=
  ∀d : Dart (EncodedOrderedCNF.graph (occs (ExactOneToOrdinarySAT.compile ψ)) table).length,
    rotation.getD (finProdFinEquiv d).val 0=(finProdFinEquiv (O.2.rotation d)).val

theorem outputLookup_cast {ψ χ : CNF Nat} (table rotation : List Nat) (he : ψ=χ) (O : Output ψ table) :
    OutputLookup χ table rotation (cast (congrArg (fun ξ=>Output ξ table) he) O) ↔
      OutputLookup ψ table rotation O := by
  subst χ
  rfl

theorem compiledSourceOutput_lookup {n : Nat} (l : Fin n → Fin 3 → Literal Nat)
    (β : Fin n → Bool) (ν : Equiv.Perm (Fin n × Fin 3))
    (hvariable : ∀o,(l (ν o).1 (ν o).2).1=(l o.1 o.2).1)
    (hcycle : ∀o p,(l o.1 o.2).1=(l p.1 p.2).1 → ν.SameCycle o p)
    (hsource : (orbitCount (incidenceRotation ν (globalClauseOrder β)) : Int)-
      Fintype.card (Fin n × Fin 3)+orbitCount (face ν (globalClauseOrder β))=
        2*Fintype.card (PairComponents (incidenceRotation ν (globalClauseOrder β)) ClauseRibbon.flip))
    (source : List Nat) (reversed : List Bool) (hlen : reversed.length=n)
    (hr : ∀c : Fin n,reversed.getD c.val false=β c)
    (ht : ∀o,source.getD (finProdFinEquiv o).val 0=(finProdFinEquiv (ν o)).val) :
    OutputLookup (sourceClauses l) (compiledVariableTable l β ν)
      (EncodedCNFRibbon.compile (occs (ExactOneToOrdinarySAT.compile (sourceClauses l)))
        (EncodedClauseRibbon.compile source reversed) (EncodedClauseOrder.compile reversed))
      (compiledSourceOutput l β ν hvariable hcycle hsource) := by
  rw [variable_table_eq l β ν source reversed hlen hr ht]
  intro d
  have hn : (compiledVariableTable l β ν).length=(occs (ExactOneToOrdinarySAT.compile (sourceClauses l))).length := by
    simp only [compiledVariableTable,List.length_ofFn]
  have hcl : (EncodedClauseOrder.compile reversed).length=(occs (ExactOneToOrdinarySAT.compile (sourceClauses l))).length := by
    rw [EncodedClauseOrder.compile_length,hlen,compiled_source_length]
  have he := compiled_incidence_euler l β ν hsource
  have heu : (orbitCount (compiledVariableOrder l β ν) : Int)+orbitCount (compiledClauseOrder l β)-
      (occs (ExactOneToOrdinarySAT.compile (sourceClauses l))).length+
      orbitCount (face (compiledVariableOrder l β ν) (compiledClauseOrder l β))=
      2*Fintype.card (PairComponents (compiledVariableOrder l β ν) (compiledClauseOrder l β)) := by
    simpa only [incidence_count,Nat.cast_add,CNFOrderedRibbon.incidence_components] using he
  have hh := EncodedCNFRibbon.compile_lookup
    (occs (ExactOneToOrdinarySAT.compile (sourceClauses l))) (compiledVariableTable l β ν)
    (EncodedClauseOrder.compile reversed) (compiledVariableOrder l β ν) (compiledClauseOrder l β)
    hn hcl (compiledVariableCertificate l β ν hvariable hcycle).lookup
    (clause_table_lookup l β reversed hlen hr) (compiledClauseOrder_sameCycle l β)
    (compiledClauseOrder_short l β) heu (finProdFinEquiv d)
  simpa only [Equiv.symm_apply_apply,compiledSourceOutput,compilerRibbonOfIncidence] using hh

theorem sourceCompilerOutput_lookup (ψ : CNF Nat) (hψ : ∀c∈ψ,c.length=3)
    (β : Fin ψ.length → Bool) (ν : Equiv.Perm (Fin ψ.length × Fin 3))
    (hvariable : ∀o,(sourceLiterals ψ (ν o).1 (ν o).2).1=(sourceLiterals ψ o.1 o.2).1)
    (hcycle : ∀o p,(sourceLiterals ψ o.1 o.2).1=(sourceLiterals ψ p.1 p.2).1 → ν.SameCycle o p)
    (hsource : (orbitCount (incidenceRotation ν (globalClauseOrder β)) : Int)-
      Fintype.card (Fin ψ.length × Fin 3)+orbitCount (face ν (globalClauseOrder β))=
        2*Fintype.card (PairComponents (incidenceRotation ν (globalClauseOrder β)) ClauseRibbon.flip))
    (source : List Nat) (reversed : List Bool) (hlen : reversed.length=ψ.length)
    (hr : ∀c : Fin ψ.length,reversed.getD c.val false=β c)
    (ht : ∀o,source.getD (finProdFinEquiv o).val 0=(finProdFinEquiv (ν o)).val) :
    OutputLookup ψ (compiledVariableTable (sourceLiterals ψ) β ν)
      (EncodedCNFRibbon.compile (occs (ExactOneToOrdinarySAT.compile ψ))
        (EncodedClauseRibbon.compile source reversed) (EncodedClauseOrder.compile reversed))
      (sourceCompilerOutput ψ hψ β ν hvariable hcycle hsource) := by
  unfold sourceCompilerOutput
  apply (outputLookup_cast _ _ (sourceClauses_sourceLiterals ψ hψ) _).mpr
  have he : EncodedCNFRibbon.compile (occs (ExactOneToOrdinarySAT.compile ψ))
      (EncodedClauseRibbon.compile source reversed) (EncodedClauseOrder.compile reversed)=
      EncodedCNFRibbon.compile (occs (ExactOneToOrdinarySAT.compile (sourceClauses (sourceLiterals ψ))))
        (EncodedClauseRibbon.compile source reversed) (EncodedClauseOrder.compile reversed) := by
    rw [sourceClauses_sourceLiterals ψ hψ]
  rw [he]
  exact compiledSourceOutput_lookup (sourceLiterals ψ) β ν hvariable hcycle hsource source reversed hlen hr ht

theorem literalRibbon_rotation (os : List EncodedCNFIndependent.Occurrence) (table : List Nat)
    (ν : Equiv.Perm (Fin os.length)) (hn : ∀i,table.getD i.val 0=(ν i).val)
    (hv : ISRegularizerSemantics.Valid (3*os.length) (EncodedOrderedCNF.graph os table))
    (R : GraphRibbon (compilerGraph os table ν hn)) :
    (SATPlanarCubicSource.literalRibbon os table ν hn hv R).rotation=R.rotation := by
  apply Equiv.ext
  rintro ⟨i,s⟩
  rfl

#print axioms sourceCompilerOutput_lookup
#print axioms literalRibbon_rotation

#print axioms compiledSourceOutput_lookup
end SourceCountingReduction.EncodedSATPhysicalInput
