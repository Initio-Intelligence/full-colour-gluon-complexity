import GluonHardness.EncodedCNFRibbonCoordinateEquiv
import GluonHardness.EncodedRibbonReindexTransport

/-! Exact equality of the executable successor table with the actual compiler
ribbon rotation, including first-return edge deletion and endpoint reversals. -/
noncomputable section
namespace SourceCountingReduction.EncodedCNFRibbon
open EncodedCNFIndependent CNFOrderedRibbon CNFOrderedRibbonCompiler
open Color.MedialNetwork VariableSubdivision SubdivisionInterpolation CoalitionRibbonSplice
open CombinatorialMap.EdgeInsertion

variable (os : List Occurrence) (table clauses : List Nat) (ν θ : Equiv.Perm (Fin os.length))
  (hn : table.length=os.length) (hcl : clauses.length=os.length)
  (ht : ∀i : Fin os.length,table.getD i.val 0=(ν i).val)
  (hu : ∀i : Fin os.length,clauses.getD i.val 0=(θ i).val)
  (hc : ∀o p,θ.SameCycle o p ↔ (os.get o).1=(os.get p).1)
  (hs : ∀o,θ o=o ∨ θ (θ o)=o ∨ θ (θ (θ o))=o)
  (hsource : (orbitCount ν : Int)+orbitCount θ-os.length+orbitCount (ClauseRibbon.face ν θ)=
      2*Fintype.card (PairComponents ν θ))

theorem compiledRawDart_rotation (d : Dart (EncodedOrderedCNF.graph os table).length) :
    compiledRawDart os table θ hc hs ((compilerRibbon os table ν θ ht hc hs hsource).rotation d)=
      (RibbonEdgeDeletion.rawRotation (standardRotation ν θ (fun o=>(os.get o).2.2)) (selectedEdges θ))
        (compiledRawDart os table θ hc hs d) := by
  change (RibbonEdgeDeletion.enumeration (selectedEdges θ)).symm
    (GraphRibbonTransport.edgeDarts (compiledEdges os table θ hc hs) (compiledReverse os table θ hc hs)
      (GraphRibbonTransport.rotation
        (RibbonEdgeDeletion.rotation (standardRotation ν θ (fun o=>(os.get o).2.2)) (selectedEdges θ))
        (GraphRibbonTransport.edgeDarts (compiledEdges os table θ hc hs) (compiledReverse os table θ hc hs)) d))=_
  rw [GraphRibbonTransport.rotation_commutes]
  exact commute_inverse (RibbonEdgeDeletion.enumeration (selectedEdges θ)) _ _
    (RibbonEdgeDeletion.enumeration_rotation _ _) _

theorem indexSelected_rotation (x : RibbonEdgeDeletion.selectedDarts (selectedEdges θ)) :
    indexSelected os θ (PermutationFirstReturn.restrict
      (standardRotation ν θ (fun o=>(os.get o).2.2)) (RibbonEdgeDeletion.selectedDarts (selectedEdges θ)) x)=
    PermutationFirstReturn.restrict (rawPermutation ν θ (fun o=>(os.get o).2.2)) (indexSubset os θ)
      (indexSelected os θ x) := by
  apply Subtype.ext
  exact EncodedRibbonReindex.restrict_transport (standardIndex os.length) _ _
    (fun a=>by simp [rawPermutation]) _ _
    (fun a=>by simp only [indexSubset,Finset.mem_filter,Finset.mem_univ,true_and,Equiv.symm_apply_apply]) x

theorem coordinate_rotation (d : Dart (EncodedOrderedCNF.graph os table).length) :
    coordinateEquiv os table θ hc hs (finProdFinEquiv ((compilerRibbon os table ν θ ht hc hs hsource).rotation d))=
      PermutationFirstReturn.restrict (rawPermutation ν θ (fun o=>(os.get o).2.2)) (indexSubset os θ)
        (coordinateEquiv os table θ hc hs (finProdFinEquiv d)) := by
  simp only [coordinateEquiv,Equiv.trans_apply,Equiv.symm_apply_apply]
  rw [compiledRawDart_rotation,RibbonEdgeDeletion.rawRotation,indexSelected_rotation]

include hn hcl hu in
/-- Literal numeric successor agreement for every compiler dart. -/
theorem compile_lookup (i : Fin ((EncodedOrderedCNF.graph os table).length*2)) :
    (compile os table clauses).getD i.val 0=
      (finProdFinEquiv ((compilerRibbon os table ν θ ht hc hs hsource).rotation (finProdFinEquiv.symm i))).val := by
  have h := EncodedRibbonReindex.compile_lookup (indexSubset os θ) (coordinateEquiv os table θ hc hs)
    (coordinates os clauses) (coordinates_length os table clauses) (coordinates_lookup os table θ hc hs clauses hu)
    (rawPermutation ν θ (fun o=>(os.get o).2.2)) (rawTable os table clauses)
    (rawTable_length os table clauses) (rawTable_lookup os table clauses ν θ hn hcl ht hu) i
  change (compile os table clauses).getD i.val 0=_ at h
  rw [h]
  have hh := coordinate_rotation os table ν θ ht hc hs hsource (finProdFinEquiv.symm i)
  simp only [Equiv.apply_symm_apply] at hh
  rw [←hh,Equiv.symm_apply_apply]

theorem compile_length : (compile os table clauses).length=(EncodedOrderedCNF.graph os table).length*2 := by
  simp only [compile,EncodedRibbonReindex.compile,List.length_map]
  exact coordinates_length os table clauses

include hn hcl hu in
/-- Whole-list equality to the constructed compiler ribbon's numbered rotation. -/
theorem compile_eq : compile os table clauses=List.ofFn
    (fun i : Fin ((EncodedOrderedCNF.graph os table).length*2)=>
      (finProdFinEquiv ((compilerRibbon os table ν θ ht hc hs hsource).rotation (finProdFinEquiv.symm i))).val) := by
  apply List.ext_getElem
  · rw [compile_length,List.length_ofFn]
  · intro i hi hj
    have hi' : i<(EncodedOrderedCNF.graph os table).length*2 := by
      simpa only [compile_length] using hi
    have hh := compile_lookup os table clauses ν θ hn hcl ht hu hc hs hsource ⟨i,hi'⟩
    simpa only [List.getD_eq_getElem _ _ hi,List.getElem_ofFn] using hh

#print axioms compile_lookup
#print axioms compile_length
#print axioms compile_eq
end SourceCountingReduction.EncodedCNFRibbon
