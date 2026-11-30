import GluonHardness.CNFOrderedSemantics
import GluonHardness.CNFIndependentIncidence

/-! Actual edge-incidence bounds for an arbitrary certified successor table. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace SourceCountingReduction.CNFOrderedDegree
open scoped BigOperators
open Cslib.Logic.PL EncodedCNFIndependent CNFIndependentKernel CNFIndependentFormula
  CNFIndependentGraph CNFIndependentDegree CNFOccurrenceCycles CNFIndependentIncidence
open CNFOrderedSemantics (Certificate)
variable {φ : CNF Nat} {table : List Nat}

theorem degree_formula (_C : Certificate φ table) (v : Nat) :
    degree (EncodedOrderedCNF.graph (occs φ) table) v =
      ∑ o : Fin (occs φ).length,
        (hit v (pairEdge o.val)+hit v (EncodedOrderedCNF.cycleEdge table o.val)+hit v (literalEdge (occs φ) o.val)+
          ∑ p : Fin (occs φ).length,if o.val<p.val ∧ (data φ).clause o=(data φ).clause p
            then hit v (3*o.val+2,3*p.val+2) else 0) := by
  classical
  unfold degree EncodedOrderedCNF.graph
  rw [sum_flatMap,sum_range]
  apply Finset.sum_congr rfl
  intro o ho
  simp only [List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    Nat.add_zero]
  simp only [←Nat.add_assoc]
  congr 1
  unfold clauseEdges
  rw [List.map_map,sum_filter,sum_range]
  apply Finset.sum_congr rfl
  intro p hp
  simp only [Function.comp_apply,decide_eq_true_eq,List.getD_eq_getElem _ _ o.isLt,
    List.getD_eq_getElem _ _ p.isLt]
  simp only [Fin.ext_iff,data,clauseOf,List.get_eq_getElem]

theorem hit_cycle_false (C : Certificate φ table) (a o : Fin (occs φ).length) :
    hit (3*a.val) (EncodedOrderedCNF.cycleEdge table o.val)=(if C.next o=a then 1 else 0) := by
  unfold hit EncodedOrderedCNF.cycleEdge
  rw [C.lookup]
  change (if 3*o.val+1=3*a.val then 1 else 0)+(if 3*(C.next o).val=3*a.val then 1 else 0)=_
  simp only [Fin.ext_iff]
  all_goals (split_ifs <;> omega)

theorem hit_cycle_true (_C : Certificate φ table) (a o : Fin (occs φ).length) :
    hit (3*a.val+1) (EncodedOrderedCNF.cycleEdge table o.val)=(if o=a then 1 else 0) := by
  unfold hit EncodedOrderedCNF.cycleEdge
  simp only [Fin.ext_iff]
  all_goals (split_ifs <;> omega)

theorem hit_cycle_clause (_C : Certificate φ table) (a o : Fin (occs φ).length) :
    hit (3*a.val+2) (EncodedOrderedCNF.cycleEdge table o.val)=0 := by
  dsimp [hit,EncodedOrderedCNF.cycleEdge]; split_ifs <;> omega

theorem degree_variable (C : Certificate φ table) (a : Fin (occs φ).length) (b : Bool) :
    degree (EncodedOrderedCNF.graph (occs φ) table) (number (.inl (a,b))).val=
      2+(if b=!(data φ).sign a then 1 else 0) := by
  have hn : (∑ o : Fin (occs φ).length,if C.next o=a then (1:Nat) else 0)=1 := by
    rw [Equiv.sum_comp C.next (fun o => if o=a then (1:Nat) else 0)]
    simp
  rw [degree_formula C]
  simp_rw [hit_pair_var,hit_literal_var,hit_clique_var]
  cases b <;> simp only [number]
  · simp_rw [hit_cycle_false C]
    simp [Finset.sum_add_distrib,ite_and,hn]
  · simp_rw [hit_cycle_true C]
    simp [Finset.sum_add_distrib,ite_and]

theorem degree_clause (C : Certificate φ table) (a : Fin (occs φ).length) :
    degree (EncodedOrderedCNF.graph (occs φ) table) (3*a.val+2)=
      (φ.get ((data φ).clause a)).length := by
  rw [degree_formula C]
  simp_rw [hit_pair_clause,hit_cycle_clause C,hit_literal_clause,hit_clique_clause]
  simp only [zero_add,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [clique_degree]
  have hm : a∈Finset.univ.filter (fun p => (data φ).clause p=(data φ).clause a) := by simp
  have he := Finset.card_erase_of_mem hm
  have hp := Finset.card_pos.mpr ⟨a,hm⟩
  rw [←clause_fiber_card φ ((data φ).clause a)]
  omega

/-- Multiplicity-sensitive degree bound, including singleton-variable duplicate edges. -/
theorem degree_le_three (C : Certificate φ table) (hφ : ∀ c∈φ,c.length≤3)
    (v : Fin (3*(occs φ).length)) : degree (EncodedOrderedCNF.graph (occs φ) table) v.val≤3 := by
  obtain ⟨w,rfl⟩ := (numbering (occs φ).length).surjective v
  rcases w with ⟨a,b⟩|a
  · change degree (EncodedOrderedCNF.graph (occs φ) table) (number (.inl (a,b))).val≤3
    rw [degree_variable C]; split_ifs <;> omega
  · change degree (EncodedOrderedCNF.graph (occs φ) table) (3*a.val+2)≤3
    rw [degree_clause C]
    exact hφ _ (List.get_mem _ _)

theorem edge_valid (C : Certificate φ table) (e : Edge) (he : e∈EncodedOrderedCNF.graph (occs φ) table) :
    e.1<3*(occs φ).length ∧ e.2<3*(occs φ).length ∧ e.1≠e.2 := by
  obtain ⟨o,ho,he⟩ := (CNFOrderedSemantics.mem_graph _ _ _).mp he
  change o<(occs φ).length at ho
  rcases he with rfl|rfl|rfl|⟨p,hp,hop,hc,rfl⟩
  · dsimp [pairEdge]; omega
  · have hn := (C.next ⟨o,ho⟩).isLt
    have he := C.lookup ⟨o,ho⟩
    dsimp only at he
    dsimp [EncodedOrderedCNF.cycleEdge]
    rw [he]
    omega
  · dsimp [literalEdge]
    split_ifs <;> omega
  · change p<(occs φ).length at hp
    dsimp; omega

#print axioms degree_variable
#print axioms degree_clause
#print axioms degree_le_three
#print axioms edge_valid
end SourceCountingReduction.CNFOrderedDegree
