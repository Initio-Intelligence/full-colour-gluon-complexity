import GluonHardness.ISRegularizerCountingGraph
import GluonHardness.CNFOrderedDegree

/-! Count unselected attachment hosts in the actual degree-deficit list. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace SourceCountingReduction.CNFOrderedDeficitCounting
open Cslib.Logic.PL
open scoped BigOperators
open EncodedCNFIndependent EncodedISRegularizer CNFIndependentFormula
open CNFIndependentGraph CNFIndependentKernel

 theorem deficit_count (N : Nat) (es : List Edge) (s : Fin N → Bool) :
    Fintype.card {d : Fin (deficits N es).length // s (ISRegularizerSemantics.attach N es d)=false}=
      ∑v : Fin N,if s v=false then 3-edgeDegree es v.val else 0 := by
  have he (d : Fin (deficits N es).length) :
      s (ISRegularizerSemantics.attach N es d)=false ↔
      (!CNFOrderedCountingGraph.extend s ((deficits N es).get d))=true := by
    change _ ↔ (!CNFOrderedCountingGraph.extend s (ISRegularizerSemantics.attach N es d).val)=true
    simp
  rw [Fintype.card_congr (Equiv.subtypeEquivRight he)]
  rw [CNFOrderedCounting.card_get_pred (deficits N es) (fun v=>!CNFOrderedCountingGraph.extend s v)]
  unfold deficits
  rw [List.countP_flatMap]
  simp only [Function.comp_def,List.countP_replicate]
  rw [←List.sum_toFinset _ List.nodup_range]
  simp only [List.toFinset_range]
  rw [←Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro v hv
  simp [CNFOrderedCountingGraph.extend_val]

variable {φ : CNF Nat} {table : List Nat} (C : CNFOrderedSemantics.Certificate φ table)

include C in
theorem deficit_split (s : Fin (3*(occs φ).length) → Bool) :
    Fintype.card {d : Fin (deficits (3*(occs φ).length) (EncodedOrderedCNF.graph (occs φ) table)).length //
      s (ISRegularizerSemantics.attach _ _ d)=false}=
    (∑o : Fin (occs φ).length,if s (number (.inl (o,(data φ).sign o)))=false then 1 else 0)+
    ∑o : Fin (occs φ).length,if s (number (.inr o))=false then 3-(φ.get ((data φ).clause o)).length else 0 := by
  rw [deficit_count]
  rw [←Equiv.sum_comp (numbering (occs φ).length)]
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  apply congrArg₂ Nat.add
  · apply Finset.sum_congr rfl
    intro o ho
    change (∑b : Bool,if s (number (.inl (o,b)))=false then
      3-edgeDegree (EncodedOrderedCNF.graph (occs φ) table) (number (.inl (o,b))).val else 0)=_
    simp_rw [ISRegularizerSemantics.edgeDegree_eq,CNFOrderedDegree.degree_variable C]
    rw [Fintype.sum_bool]
    cases hs : (data φ).sign o <;> simp [hs]
  · apply Finset.sum_congr rfl
    intro o ho
    rw [ISRegularizerSemantics.edgeDegree_eq]
    change (if s (number (.inr o))=false then 3-CNFIndependentIncidence.degree _ (3*o.val+2) else 0)=_
    rw [CNFOrderedDegree.degree_clause C]

theorem occurrence_weight (f : Fin φ.length → Nat) :
    (∑o : Fin (occs φ).length,f ((data φ).clause o))=
      ∑c : Fin φ.length,(φ.get c).length*f c := by
  rw [←Finset.sum_fiberwise' Finset.univ (data φ).clause f]
  apply Finset.sum_congr rfl
  intro c hc
  simp only [Finset.sum_const,smul_eq_mul]
  rw [CNFIndependentDegree.clause_fiber_card φ c]

 theorem selected_clause_weight (w : CNFIndependentCounting.Witness (CNFOrderedSemantics.data C))
    (f : Fin φ.length → Nat) :
    (∑o : Fin (occs φ).length,if CNFIndependentCounting.selection _ w (.inr o) then
      f ((data φ).clause o) else 0)=∑c : Fin φ.length,f c := by
  have he := Equiv.sum_comp (CNFIndependentCounting.selectedClausesEquiv _ w) f
  change (∑o : {o : Fin (occs φ).length // CNFIndependentCounting.selection _ w (.inr o)=true}, f ((data φ).clause o.val))=_ at he
  rw [←Finset.sum_subtype (Finset.univ.filter (fun o : Fin (occs φ).length=>
    CNFIndependentCounting.selection _ w (.inr o)=true)) (by simp) (fun o=>f ((data φ).clause o))] at he
  simpa only [Finset.sum_filter] using he

 theorem false_occurrence_count (σ : Nat → Bool) :
    (∑o : Fin (occs φ).length,if Literal.eval σ ((occs φ).get o).2=false then 1 else 0)=
      ExactOneToOrdinarySATCounting.falseCount φ σ := by
  have hc := CNFOrderedCounting.card_get_pred (occs φ) (fun x=>!Literal.eval σ x.2)
  rw [Fintype.card_subtype] at hc
  simp only [Finset.card_eq_sum_ones,Finset.sum_filter] at hc
  simp only [Bool.not_eq_true_eq_eq_false] at hc
  rw [hc]
  unfold occs EncodedCNFIndependent.occurrences
  rw [List.countP_flatMap]
  simp only [Function.comp_def,List.countP_map]
  rw [←List.sum_toFinset _ List.nodup_range]
  simp only [List.toFinset_range]
  rw [←Fin.sum_univ_eq_sum_range]
  change (∑c : Fin φ.length,(φ.getD c.val []).countP (fun l=>!Literal.eval σ l))=_
  simp only [List.getD_eq_getElem _ _ (Fin.isLt _)]
  exact Fin.sum_univ_fun_getElem φ (fun c=>c.countP (fun l=>!Literal.eval σ l))

def witnessSelection (w : CNFIndependentCounting.Witness (CNFOrderedSemantics.data C)) :
    Fin (3*(occs φ).length) → Bool :=
  (CNFOrderedCountingGraph.selectionsEquiv (occs φ).length).symm (CNFIndependentCounting.selection _ w)

 theorem witnessSelection_number (w : CNFIndependentCounting.Witness (CNFOrderedSemantics.data C))
    (v : Vertex (occs φ).length) :
    witnessSelection C w (number v)=CNFIndependentCounting.selection _ w v :=
  congrFun ((CNFOrderedCountingGraph.selectionsEquiv _).apply_symm_apply (CNFIndependentCounting.selection _ w)) v

 theorem deficit_identity (w : CNFIndependentCounting.Witness (CNFOrderedSemantics.data C)) :
    Fintype.card {d : Fin (deficits (3*(occs φ).length) (EncodedOrderedCNF.graph (occs φ) table)).length //
      witnessSelection C w (ISRegularizerSemantics.attach _ _ d)=false}+
      (∑c : Fin φ.length,(3-(φ.get c).length))=
    ExactOneToOrdinarySATCounting.falseCount φ (CNFOrderedCounting.extend C w.1)+
      ∑c : Fin φ.length,(φ.get c).length*(3-(φ.get c).length) := by
  rw [deficit_split C]
  simp_rw [witnessSelection_number]
  have hv : (∑o : Fin (occs φ).length,
      if CNFIndependentCounting.selection _ w (.inl (o,(data φ).sign o))=false then 1 else 0)=
      ExactOneToOrdinarySATCounting.falseCount φ (CNFOrderedCounting.extend C w.1) := by
    rw [←false_occurrence_count]
    apply Finset.sum_congr rfl
    intro o ho
    have ht := CNFOrderedCounting.extend_lookup C w.1 o
    change CNFOrderedCounting.extend C w.1 ((occs φ).get o).2.1=w.1.val o at ht
    simp only [CNFIndependentCounting.selection,Sum.elim_inl,Literal.eval]
    simp only [ht]
    change (if ((data φ).sign o==w.1.val o)=false then 1 else 0)=
      (if (w.1.val o==(data φ).sign o)=false then 1 else 0)
    rw [Bool.beq_comm]
  rw [hv]
  have hs := selected_clause_weight C w (fun c=>3-(φ.get c).length)
  have hu : (∑o : Fin (occs φ).length,
      if CNFIndependentCounting.selection _ w (.inr o)=false then 3-(φ.get ((data φ).clause o)).length else 0)+
      (∑c : Fin φ.length,(3-(φ.get c).length))=
      ∑c : Fin φ.length,(φ.get c).length*(3-(φ.get c).length) := by
    rw [←hs,←Finset.sum_add_distrib,←occurrence_weight]
    apply Finset.sum_congr rfl
    intro o ho
    cases CNFIndependentCounting.selection _ w (.inr o) <;> simp
  omega

#print axioms deficit_identity
end SourceCountingReduction.CNFOrderedDeficitCounting
