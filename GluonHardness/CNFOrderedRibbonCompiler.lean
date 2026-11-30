import GluonHardness.CNFOrderedRibbonCompilerEndpoints

/-! The actual ordered-CNF compiler edge list inherits the constructed genus-zero
ribbon. Every list position has an explicit selected-edge correspondence and
orientation. No planarity or graph-isomorphism premise is assumed. -/
noncomputable section
namespace SourceCountingReduction.CNFOrderedRibbonCompiler
open CNFIndependentFormula EncodedCNFIndependent CNFOrderedRibbon VariableSubdivision SubdivisionInterpolation
open CoalitionRibbonSplice CombinatorialMap.EdgeInsertion

variable (os : List Occurrence) (table : List Nat)
  (ν θ : Equiv.Perm (Fin os.length))
  (hn : ∀ o : Fin os.length,table.getD o.val 0=(ν o).val)
  (hc : ∀ o p,θ.SameCycle o p ↔ (os.get o).1=(os.get p).1)
  (hs : ∀ o,θ o=o ∨ θ (θ o)=o ∨ θ (θ (θ o))=o)

def compiledSelected : Fin (EncodedOrderedCNF.graph os table).length ≃ selectedEdges θ :=
  (compiledKeyEquiv os table).trans (selectedKeyEquiv os θ hc hs).symm

def compiledEdges : Fin (EncodedOrderedCNF.graph os table).length ≃ Fin (selectedEdges θ).card :=
  (compiledSelected os table θ hc hs).trans (RibbonEdgeDeletion.edgeIndex (selectedEdges θ))

def compiledReverse (i : Fin (EncodedOrderedCNF.graph os table).length) : Bool :=
  edgeReverse θ (finProdFinEquiv.symm (compiledSelected os table θ hc hs i).val)

theorem compiledSelected_key (i : Fin (EncodedOrderedCNF.graph os table).length) :
    edgeKey θ (finProdFinEquiv.symm (compiledSelected os table θ hc hs i).val)=
      (compiledKeyEquiv os table i).val := by
  exact congrArg Subtype.val ((selectedKeyEquiv os θ hc hs).apply_symm_apply
    (compiledKeyEquiv os table i))

include hn in
theorem compiled_endpoints (i : Fin (EncodedOrderedCNF.graph os table).length) :
    (EncodedOrderedCNF.graph os table).get i=
      if compiledReverse os table θ hc hs i then
        ((selectedGraph ν θ (fun x=>(os.get x).2.2)).right (compiledEdges os table θ hc hs i) |>.val,
         (selectedGraph ν θ (fun x=>(os.get x).2.2)).left (compiledEdges os table θ hc hs i) |>.val)
      else
        ((selectedGraph ν θ (fun x=>(os.get x).2.2)).left (compiledEdges os table θ hc hs i) |>.val,
         (selectedGraph ν θ (fun x=>(os.get x).2.2)).right (compiledEdges os table θ hc hs i) |>.val) := by
  rw [compiledKey_lookup,←compiledSelected_key os table θ hc hs]
  have he := edgeKey_endpoints os table ν θ hn
    (finProdFinEquiv.symm (compiledSelected os table θ hc hs i).val).1
    (finProdFinEquiv.symm (compiledSelected os table θ hc hs i).val).2
  simpa only [Prod.mk.eta,Equiv.apply_symm_apply,compiledReverse,compiledEdges,
    Equiv.trans_apply,selectedGraph_left,selectedGraph_right,Equiv.symm_apply_apply] using he

def compilerRibbon
    (hsource : (orbitCount ν : Int)+orbitCount θ-os.length+orbitCount (ClauseRibbon.face ν θ)=
      2*Fintype.card (PairComponents ν θ)) : GraphRibbon (compilerGraph os table ν hn) :=
  GraphRibbonTransport.transportEdges
    (selectedRibbon ν θ (fun x=>(os.get x).2.2) hsource)
    (Equiv.refl _) (compiledEdges os table θ hc hs) (compiledReverse os table θ hc hs)
    (fun i=>by
      apply Fin.ext
      have h := congrArg Prod.fst (compiled_endpoints os table ν θ hn hc hs i)
      cases hi : compiledReverse os table θ hc hs i <;>
        simpa only [hi,Bool.false_eq_true,ite_false,ite_true,Equiv.refl_apply,compilerGraph] using h.symm)
    (fun i=>by
      apply Fin.ext
      have h := congrArg Prod.snd (compiled_endpoints os table ν θ hn hc hs i)
      cases hi : compiledReverse os table θ hc hs i <;>
        simpa only [hi,Bool.false_eq_true,ite_false,ite_true,Equiv.refl_apply,compilerGraph] using h.symm)

def compilerRibbonOfIncidence
    (hsource : (orbitCount (ClauseRibbon.incidenceRotation ν θ) : Int)-os.length+
      orbitCount (ClauseRibbon.face ν θ)=
        2*Fintype.card (PairComponents (ClauseRibbon.incidenceRotation ν θ) ClauseRibbon.flip)) :
    GraphRibbon (compilerGraph os table ν hn) :=
  compilerRibbon os table ν θ hn hc hs (by
    simpa only [ClauseRibbon.incidence_count,Nat.cast_add,incidence_components] using hsource)

/-- Instantiate the bridge at the actual occurrence list and checked successor
certificate used by the executable ordered-CNF compiler. -/
def certifiedCompilerRibbon {φ : Cslib.Logic.PL.CNF Nat} {table : List Nat}
    (C : CNFOrderedSemantics.Certificate φ table)
    (θ : Equiv.Perm (Fin (occs φ).length))
    (hc : ∀ o p,θ.SameCycle o p ↔ ((occs φ).get o).1=((occs φ).get p).1)
    (hs : ∀ o,θ o=o ∨ θ (θ o)=o ∨ θ (θ (θ o))=o)
    (hsource : (orbitCount (ClauseRibbon.incidenceRotation C.next θ) : Int)-(occs φ).length+
      orbitCount (ClauseRibbon.face C.next θ)=
        2*Fintype.card (PairComponents (ClauseRibbon.incidenceRotation C.next θ) ClauseRibbon.flip)) :
    GraphRibbon (compilerGraph (occs φ) table C.next C.lookup) :=
  compilerRibbonOfIncidence (occs φ) table C.next θ C.lookup hc hs hsource

#print axioms compiled_endpoints
#print axioms compilerRibbon
#print axioms compilerRibbonOfIncidence
#print axioms certifiedCompilerRibbon
end SourceCountingReduction.CNFOrderedRibbonCompiler
