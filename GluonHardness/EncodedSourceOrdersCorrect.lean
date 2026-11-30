import GluonHardness.EncodedSourceOrders

noncomputable section
namespace SourceCountingReduction.EncodedSourceOrders
open Cslib.Logic.PL Cslib.Complexity SATIncidenceRibbon ClauseRibbon
open Color.MedialNetwork VariableSubdivision SubdivisionInterpolation

variable (φ : CNF Nat) (hφ : ∀c∈φ,c.length=3)
  {d : Graph.OrthogonalDrawing} (hd : Graph.IsPlanarOrthogonalDrawing (SAT.incidenceGraph φ) d)
  (R : GraphRibbon (DrawingSourceSubdivision.sourceGraph hd))
  (table : List Nat)
  (ht : ∀a : Dart (SAT.incidenceGraph φ).2.length,
    table.getD (finProdFinEquiv a).val 0=(finProdFinEquiv (R.rotation a)).val)

include hφ in
theorem edge_eq (o : Fin φ.length × Fin 3) :
    edge φ o.1.val o.2.val=(sourceEdgeEquiv φ hφ o).val := by
  have hp : (φ.getD o.1.val []).getD o.2.val (0,false)=sourceLiterals φ o.1 o.2 := by
    rw [List.getD_eq_getElem _ _ o.1.isLt]
    rfl
  rw [edge,hp]
  change (Cslib.Logic.PL.occurrences φ).idxOf (occurrenceAt φ o)=(occurrenceIndex φ hφ o).val
  have hh := occurrenceIndex_lookup φ hφ o
  rw [List.get_eq_getElem] at hh
  rw [←hh]
  exact (occurrences_nodup φ).idxOf_getElem _ (occurrenceIndex φ hφ o).isLt

theorem occurrence_get (o : Fin φ.length × Fin 3) :
    (Cslib.Logic.PL.occurrences φ).getD (sourceEdgeEquiv φ hφ o).val (0,0,(0,false))=occurrenceAt φ o := by
  change (Cslib.Logic.PL.occurrences φ).getD (occurrenceIndex φ hφ o).val (0,0,(0,false))=_
  rw [List.getD_eq_getElem _ _ (occurrenceIndex φ hφ o).isLt]
  exact occurrenceIndex_lookup φ hφ o

theorem rotation_variable (o : Fin φ.length × Fin 3) :
    R.rotation (sourceEdgeEquiv φ hφ o,1)=(sourceEdgeEquiv φ hφ (variableOrder φ hφ hd R o),1) := by
  have h := congrArg (sourceDartEquiv φ hφ)
    (restrictSnd_step (extractedRotation φ hφ hd R) (extracted_preserves_side φ hφ hd R) 0 o)
  rw [extracted_commutes] at h
  exact h.symm

theorem rotation_clause (o : Fin φ.length × Fin 3) :
    R.rotation (sourceEdgeEquiv φ hφ o,0)=(sourceEdgeEquiv φ hφ (clauseOrder φ hφ hd R o),0) := by
  have h := congrArg (sourceDartEquiv φ hφ)
    (restrictSnd_step (extractedRotation φ hφ hd R) (extracted_preserves_side φ hφ hd R) 1 o)
  rw [extracted_commutes] at h
  exact h.symm

include ht in
theorem successor_variable (o : Fin φ.length × Fin 3) :
    successor φ table (finProdFinEquiv o).val 1=occurrenceAt φ (variableOrder φ hφ hd R o) := by
  have hc : (finProdFinEquiv o).val/3=o.1.val := by simp only [finProdFinEquiv,Equiv.coe_fn_mk]; omega
  have hp : (finProdFinEquiv o).val%3=o.2.val := by simp only [finProdFinEquiv,Equiv.coe_fn_mk]; omega
  rw [successor,hc,hp,edge_eq φ hφ]
  have hi : 2*(sourceEdgeEquiv φ hφ o).val+1=(finProdFinEquiv (sourceEdgeEquiv φ hφ o,(1 : Fin 2))).val := by
    simp [finProdFinEquiv,Nat.mul_comm,Nat.add_comm]
  rw [hi,ht,rotation_variable]
  have hh : (finProdFinEquiv (sourceEdgeEquiv φ hφ (variableOrder φ hφ hd R o),(1 : Fin 2))).val/2=
      (sourceEdgeEquiv φ hφ (variableOrder φ hφ hd R o)).val := by
    simp only [finProdFinEquiv,Equiv.coe_fn_mk,Fin.val_one]; omega
  rw [hh,occurrence_get]

include ht in
theorem successor_clause (o : Fin φ.length × Fin 3) :
    successor φ table (finProdFinEquiv o).val 0=occurrenceAt φ (clauseOrder φ hφ hd R o) := by
  have hc : (finProdFinEquiv o).val/3=o.1.val := by simp only [finProdFinEquiv,Equiv.coe_fn_mk]; omega
  have hp : (finProdFinEquiv o).val%3=o.2.val := by simp only [finProdFinEquiv,Equiv.coe_fn_mk]; omega
  rw [successor,hc,hp,edge_eq φ hφ]
  have hi : 2*(sourceEdgeEquiv φ hφ o).val+0=(finProdFinEquiv (sourceEdgeEquiv φ hφ o,(0 : Fin 2))).val := by
    simp [finProdFinEquiv,Nat.mul_comm]
  rw [hi,ht,rotation_clause]
  have hh : (finProdFinEquiv (sourceEdgeEquiv φ hφ (clauseOrder φ hφ hd R o),(0 : Fin 2))).val/2=
      (sourceEdgeEquiv φ hφ (clauseOrder φ hφ hd R o)).val := by
    simp [finProdFinEquiv,Nat.mul_comm]
  rw [hh,occurrence_get]

include ht in
theorem next_eq (o : Fin φ.length × Fin 3) :
    next φ table (finProdFinEquiv o).val=(finProdFinEquiv (variableOrder φ hφ hd R o)).val := by
  rw [next,successor_variable φ hφ hd R table ht]
  simp [occurrenceAt,finProdFinEquiv,Nat.mul_comm,Nat.add_comm]

include ht in
theorem reversedAt_eq (c : Fin φ.length) :
    reversedAt φ table c.val=clauseReversed φ hφ hd R c := by
  have hi : 3*c.val=(finProdFinEquiv (c,(0 : Fin 3))).val := by simp [finProdFinEquiv,Nat.mul_comm]
  rw [reversedAt,hi,successor_clause φ hφ hd R table ht,clauseOrder_eq_global]
  change decide ((clauseNext (clauseReversed φ hφ hd R c) 0).val=2)=_
  cases hb : clauseReversed φ hφ hd R c <;> rfl

theorem variableTable_length : (variableTable φ table).length=φ.length*3 := by simp [variableTable]
theorem reversals_length : (reversals φ table).length=φ.length := by simp [reversals]

include ht in
theorem variableTable_lookup (o : Fin φ.length × Fin 3) :
    (variableTable φ table).getD (finProdFinEquiv o).val 0=(finProdFinEquiv (variableOrder φ hφ hd R o)).val := by
  rw [List.getD_eq_getElem _ _ (by rw [variableTable_length]; exact (finProdFinEquiv o).isLt)]
  simp only [variableTable,List.getElem_map,List.getElem_range]
  exact next_eq φ hφ hd R table ht o

include ht in
theorem reversals_lookup (c : Fin φ.length) :
    (reversals φ table).getD c.val false=clauseReversed φ hφ hd R c := by
  rw [List.getD_eq_getElem _ _ (by rw [reversals_length]; exact c.isLt)]
  simp only [reversals,List.getElem_map,List.getElem_range]
  exact reversedAt_eq φ hφ hd R table ht c

include ht in
theorem variableTable_eq : variableTable φ table=List.ofFn
    (fun i : Fin (φ.length*3)=>(finProdFinEquiv (variableOrder φ hφ hd R (finProdFinEquiv.symm i))).val) := by
  apply List.ext_getElem
  · simp [variableTable_length]
  · intro i hi hj
    have hi' : i<φ.length*3 := by simpa only [variableTable_length] using hi
    have hh := variableTable_lookup φ hφ hd R table ht (finProdFinEquiv.symm ⟨i,hi'⟩)
    simp only [Equiv.apply_symm_apply] at hh
    simpa only [List.getD_eq_getElem _ _ hi,List.getElem_ofFn] using hh

include ht in
theorem reversals_eq : reversals φ table=List.ofFn (clauseReversed φ hφ hd R) := by
  apply List.ext_getElem
  · simp [reversals_length]
  · intro i hi hj
    have hi' : i<φ.length := by simpa only [reversals_length] using hi
    have hh := reversals_lookup φ hφ hd R table ht ⟨i,hi'⟩
    simpa only [List.getD_eq_getElem _ _ hi,List.getElem_ofFn] using hh

#print axioms variableTable_eq
#print axioms reversals_eq
end SourceCountingReduction.EncodedSourceOrders
