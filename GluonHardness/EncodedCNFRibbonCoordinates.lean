import GluonHardness.EncodedCNFRibbonRaw

noncomputable section
namespace SourceCountingReduction.EncodedCNFRibbon
open EncodedCNFIndependent CNFOrderedRibbon CNFOrderedRibbonCompiler

variable {O : Nat} (clauses : List Nat) (θ : Equiv.Perm (Fin O))
  (ht : ∀i : Fin O,clauses.getD i.val 0=(θ i).val)

include ht in
theorem rawKey_eq (o : Fin O) (j : Fin 4) :
    rawKey clauses (finProdFinEquiv (o,j)).val=edgeKey θ (o,j) := by
  have hd : (finProdFinEquiv (o,j)).val/4=o.val := by simp only [finProdFinEquiv,Equiv.coe_fn_mk]; omega
  have hm : (finProdFinEquiv (o,j)).val%4=j.val := by simp only [finProdFinEquiv,Equiv.coe_fn_mk]; omega
  rw [rawKey,hd,hm,ht]
  simp only [edgeKey,Fin.ext_iff,show (3 : Fin 4).val=3 from rfl]

include ht in
theorem retained_eq (o : Fin O) (j : Fin 4) :
    retained clauses (finProdFinEquiv (o,j)).val=true ↔ finProdFinEquiv (o,j)∈selectedEdges θ := by
  have hd : (finProdFinEquiv (o,j)).val/4=o.val := by simp only [finProdFinEquiv,Equiv.coe_fn_mk]; omega
  have hm : (finProdFinEquiv (o,j)).val%4=j.val := by simp only [finProdFinEquiv,Equiv.coe_fn_mk]; omega
  rw [retained,hd,hm,ht,ht,mem_selectedEdges]
  simp only [decide_eq_true_eq,keepClause,ne_eq,Fin.ext_iff,show (3 : Fin 4).val=3 from rfl,Fin.lt_def]

include ht in
theorem reverse_eq (o : Fin O) (j : Fin 4) :
    reverse clauses (finProdFinEquiv (o,j)).val=edgeReverse θ (o,j) := by
  have hd : (finProdFinEquiv (o,j)).val/4=o.val := by simp only [finProdFinEquiv,Equiv.coe_fn_mk]; omega
  have hm : (finProdFinEquiv (o,j)).val%4=j.val := by simp only [finProdFinEquiv,Equiv.coe_fn_mk]; omega
  rw [reverse,hd,hm,ht]
  simp only [edgeReverse,Fin.ext_iff,Fin.val_two,show (3 : Fin 4).val=3 from rfl,Fin.lt_def]

theorem find_range_unique (N : Nat) (pred : Nat → Bool) (w : Fin N)
    (hw : pred w.val=true) (hu : ∀i : Fin N,pred i.val=true → i=w) :
    (List.range N).find? pred=some w.val := by
  apply List.find?_eq_some_iff_getElem.mpr
  refine ⟨hw,w.val,by simpa using w.isLt,by simp,?_⟩
  intro j hj
  simp only [List.getElem_range]
  have hn : pred j≠true := by
    intro hh
    have he := congrArg Fin.val (hu ⟨j,by omega⟩ hh)
    dsimp only at he
    omega
  rw [Bool.eq_false_iff.mpr hn]
  rfl

theorem edgeCoordinate_eq (os : List Occurrence) (θ : Equiv.Perm (Fin os.length))
    (ht : ∀i : Fin os.length,clauses.getD i.val 0=(θ i).val)
    (hc : ∀o p,θ.SameCycle o p ↔ (os.get o).1=(os.get p).1)
    (e : selectedEdges θ) :
    edgeCoordinate os.length clauses (selectedKey os θ hc e).val=e.val.val := by
  have hret (a : Fin (os.length*4)) : retained clauses a.val=true ↔ a∈selectedEdges θ := by
    obtain ⟨⟨o,j⟩,rfl⟩ := finProdFinEquiv.surjective a
    exact retained_eq clauses θ ht o j
  have hkey (a : Fin (os.length*4)) : rawKey clauses a.val=edgeKey θ (finProdFinEquiv.symm a) := by
    obtain ⟨⟨o,j⟩,rfl⟩ := finProdFinEquiv.surjective a
    rw [Equiv.symm_apply_apply]
    exact rawKey_eq clauses θ ht o j
  have hh : (List.range (os.length*4)).find? (fun a=>retained clauses a &&
      decide (rawKey clauses a=(selectedKey os θ hc e).val))=some e.val.val := by
    apply find_range_unique _ _ e.val
    · simp only [Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨(hret e.val).mpr e.property,hkey e.val⟩
    · intro i hi
      simp only [Bool.and_eq_true,decide_eq_true_eq] at hi
      let a : selectedEdges θ := ⟨i,(hret i).mp hi.1⟩
      have he : selectedKey os θ hc a=selectedKey os θ hc e := by
        apply Subtype.ext
        exact (hkey i).symm.trans hi.2
      exact congrArg Subtype.val (selectedKey_injective os θ hc he)
  rw [edgeCoordinate,hh]
  rfl

#print axioms edgeCoordinate_eq
end SourceCountingReduction.EncodedCNFRibbon
