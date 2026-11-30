import GluonHardness.EncodedCNFRibbonCoordinates

noncomputable section
namespace SourceCountingReduction.EncodedCNFRibbon
open Color.MedialNetwork EncodedCNFIndependent CNFOrderedRibbon CNFOrderedRibbonCompiler
open VariableSubdivision SubdivisionInterpolation

variable (os : List Occurrence) (table : List Nat) (θ : Equiv.Perm (Fin os.length))
  (hc : ∀o p,θ.SameCycle o p ↔ (os.get o).1=(os.get p).1)
  (hs : ∀o,θ o=o ∨ θ (θ o)=o ∨ θ (θ (θ o))=o)

def compiledRawDart : Dart (EncodedOrderedCNF.graph os table).length ≃
    RibbonEdgeDeletion.selectedDarts (selectedEdges θ) :=
  (GraphRibbonTransport.edgeDarts (compiledEdges os table θ hc hs) (compiledReverse os table θ hc hs)).trans
    (RibbonEdgeDeletion.enumeration (selectedEdges θ)).symm

theorem compiledRawDart_val (i : Fin (EncodedOrderedCNF.graph os table).length) (s : Fin 2) :
    (compiledRawDart os table θ hc hs (i,s)).val=
      ((compiledSelected os table θ hc hs i).val,
        if compiledReverse os table θ hc hs i then (Equiv.swap 0 1) s else s) := by
  simp only [compiledRawDart,Equiv.trans_apply,GraphRibbonTransport.edgeDarts_apply]
  change (((RibbonEdgeDeletion.edgeIndex (selectedEdges θ)).symm (compiledEdges os table θ hc hs i)).val,_)=_
  simp only [compiledEdges,Equiv.trans_apply,Equiv.symm_apply_apply]
  rfl

def indexSubset : Finset (Fin (os.length*8)) := by
  classical
  exact Finset.univ.filter (fun i=>(standardIndex os.length).symm i∈RibbonEdgeDeletion.selectedDarts (selectedEdges θ))

def indexSelected : RibbonEdgeDeletion.selectedDarts (selectedEdges θ) ≃ indexSubset os θ where
  toFun d := ⟨standardIndex os.length d.val,by simpa only [indexSubset,Finset.mem_filter,
    Finset.mem_univ,true_and,Equiv.symm_apply_apply] using d.property⟩
  invFun i := ⟨(standardIndex os.length).symm i.val,by simpa only [indexSubset,Finset.mem_filter,
    Finset.mem_univ,true_and] using i.property⟩
  left_inv d := by apply Subtype.ext; exact Equiv.symm_apply_apply _ _
  right_inv i := by apply Subtype.ext; exact Equiv.apply_symm_apply _ _

def coordinateEquiv : Fin ((EncodedOrderedCNF.graph os table).length*2) ≃ indexSubset os θ :=
  finProdFinEquiv.symm.trans ((compiledRawDart os table θ hc hs).trans (indexSelected os θ))

theorem coordinates_length (clauses : List Nat) :
    (coordinates os clauses).length=(EncodedOrderedCNF.graph os table).length*2 := by
  simp only [coordinates,List.length_map,List.length_range,graph_length]

theorem keys_lookup (i : Fin (EncodedOrderedCNF.graph os table).length) :
    (keys os).getD i.val (0,0)=(compiledKeyEquiv os table i).val := by
  rw [List.getD_eq_getElem _ _ (by rw [←graph_length os table]; exact i.isLt)]
  rfl

theorem coordinates_lookup (clauses : List Nat)
    (ht : ∀i : Fin os.length,clauses.getD i.val 0=(θ i).val)
    (i : Fin ((EncodedOrderedCNF.graph os table).length*2)) :
    (coordinates os clauses).getD i.val 0=(coordinateEquiv os table θ hc hs i).val.val := by
  obtain ⟨⟨k,s⟩,rfl⟩ := (finProdFinEquiv : Dart (EncodedOrderedCNF.graph os table).length ≃ _).surjective i
  have hd : (finProdFinEquiv (k,s)).val/2=k.val := by
    simp only [finProdFinEquiv,Equiv.coe_fn_mk]; omega
  have hm : (finProdFinEquiv (k,s)).val%2=s.val := by
    simp only [finProdFinEquiv,Equiv.coe_fn_mk]; omega
  rw [List.getD_eq_getElem _ _ (by rw [coordinates_length os table]; exact (finProdFinEquiv (k,s)).isLt)]
  simp only [coordinates,List.getElem_map,List.getElem_range,hd,hm,keys_lookup]
  have hk : (selectedKey os θ hc (compiledSelected os table θ hc hs k)).val=
      (compiledKeyEquiv os table k).val := compiledSelected_key os table θ hc hs k
  rw [←hk,edgeCoordinate_eq clauses os θ ht hc]
  have hr : reverse clauses (compiledSelected os table θ hc hs k).val.val=
      compiledReverse os table θ hc hs k := by
    let e := (compiledSelected os table θ hc hs k).val
    have hh := reverse_eq clauses θ ht (finProdFinEquiv.symm e).1 (finProdFinEquiv.symm e).2
    simpa only [Prod.mk.eta,Equiv.apply_symm_apply,compiledReverse,e] using hh
  rw [hr]
  simp only [coordinateEquiv,Equiv.trans_apply,Equiv.symm_apply_apply]
  change _=(standardIndex os.length (compiledRawDart os table θ hc hs (k,s)).val).val
  rw [compiledRawDart_val,standardIndex_val]
  cases hb : compiledReverse os table θ hc hs k <;> fin_cases s <;> simp [hb]

#print axioms coordinates_lookup
end SourceCountingReduction.EncodedCNFRibbon
