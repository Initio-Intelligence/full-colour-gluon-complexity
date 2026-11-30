import GluonHardness.EncodedClauseRibbonEncoding

noncomputable section
namespace SourceCountingReduction.EncodedClauseRibbon
open ClauseRibbon Cslib.Logic.PL CNFIndependentFormula

/-- The source table is indexed by the genuine clause/literal-position numbering. -/
theorem fan_eq {n : Nat} (source : List Nat) (ν : Equiv.Perm (Fin n × Fin 3))
    (ht : ∀o,source.getD (finProdFinEquiv o).val 0=(finProdFinEquiv (ν o)).val)
    (d : (Fin n × Fin 3) × Fin 3) :
    fan source (rawIndex n d).val=(rawIndex n (variableFan ν d)).val := by
  have hm : (rawIndex n d).val%3=d.2.val := by rw [rawIndex_val]; omega
  have hd : (rawIndex n d).val/3=(finProdFinEquiv d.1).val := by
    rw [rawIndex_val]
    simp only [finProdFinEquiv,Equiv.coe_fn_mk]
    omega
  rw [fan,hm,hd,ht]
  rcases d with ⟨⟨c,p⟩,j⟩
  fin_cases j <;> simp [variableFan,rawIndex_val,finProdFinEquiv] <;> omega

theorem compile_length (source : List Nat) (reversed : List Bool) :
    (compile source reversed).length=reversed.length*9 := by
  simp [compile,encoding_length]

theorem compile_lookup (source : List Nat) (reversed : List Bool)
    (ν : Equiv.Perm (Fin reversed.length × Fin 3))
    (ht : ∀o,source.getD (finProdFinEquiv o).val 0=(finProdFinEquiv (ν o)).val)
    (d : (Fin reversed.length × Fin 3) × Fin 3) :
    (compile source reversed).getD
      (expandedOccurrenceEnumeration (fun c=>reversed.getD c.val false) d).val 0=
      (expandedOccurrenceEnumeration (fun c=>reversed.getD c.val false) (variableFan ν d)).val := by
  have hi := (expandedOccurrenceEnumeration (fun c=>reversed.getD c.val false) d).isLt
  rw [List.getD_eq_getElem _ _ (by simpa only [compile_length] using hi)]
  simp only [compile,List.getElem_map,List.getElem_range]
  rw [encoding_index,fan_eq source ν ht,encoding_lookup]

/-- Exact equality with the previously constructed literal successor table,
not just equality of its cycle relation. -/
theorem compile_eq (source : List Nat) (reversed : List Bool)
    (l : Fin reversed.length → Fin 3 → Literal Nat)
    (ν : Equiv.Perm (Fin reversed.length × Fin 3))
    (ht : ∀o,source.getD (finProdFinEquiv o).val 0=(finProdFinEquiv (ν o)).val) :
    compile source reversed=compiledVariableTable l (fun c=>reversed.getD c.val false) ν := by
  apply List.ext_getElem
  · rw [compile_length,compiledVariableTable,List.length_ofFn,compiled_source_length]
  · intro i hi hj
    have hi' : i<(occs (ExactOneToOrdinarySAT.compile (sourceClauses l))).length := by
      simpa only [compiledVariableTable,List.length_ofFn] using hj
    obtain ⟨d,hd⟩ := (compiledOccurrenceEquiv l (fun c=>reversed.getD c.val false)).surjective ⟨i,hi'⟩
    have hid : (expandedOccurrenceEnumeration (fun c=>reversed.getD c.val false) d).val=i :=
      congrArg Fin.val hd
    have hh := compile_lookup source reversed ν ht d
    rw [hid,List.getD_eq_getElem _ _ hi] at hh
    rw [hh]
    simp only [compiledVariableTable,List.getElem_ofFn]
    rw [←hd,compiledVariableOrder_step]
    rfl

#print axioms fan_eq
#print axioms compile_eq
end SourceCountingReduction.EncodedClauseRibbon
