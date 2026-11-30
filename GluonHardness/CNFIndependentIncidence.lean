import GluonHardness.CNFIndependentDegree

/-! Edge-incidence degree of the literal multigraph; repeated edges count repeatedly. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace SourceCountingReduction.CNFIndependentIncidence
open scoped BigOperators
open Cslib.Logic.PL EncodedCNFIndependent CNFIndependentKernel CNFIndependentFormula
  CNFIndependentGraph CNFIndependentDegree CNFOccurrenceCycles

def hit (v : Nat) (e : Edge) : Nat := (if e.1=v then 1 else 0)+(if e.2=v then 1 else 0)
def degree (es : List Edge) (v : Nat) : Nat := (es.map (hit v)).sum

theorem sum_flatMap {α β : Type} (l : List α) (f : α → List β) (g : β → Nat) :
    ((l.flatMap f).map g).sum=(l.map (fun a => ((f a).map g).sum)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons,ih]

theorem sum_filter {α : Type} (l : List α) (p : α → Bool) (f : α → Nat) :
    ((l.filter p).map f).sum=(l.map (fun a => if p a then f a else 0)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h:p a <;> simp [h,ih]

theorem sum_range (n : Nat) (f : Nat → Nat) :
    ((List.range n).map f).sum=∑ i : Fin n,f i.val := by
  rw [←finRange_values,List.map_map,←List.ofFn_eq_map]
  exact Fin.sum_ofFn _

theorem degree_formula (φ : CNF Nat) (v : Nat) :
    degree (EncodedCNFIndependent.compile φ) v =
      ∑ o : Fin (occs φ).length,
        (hit v (pairEdge o.val)+hit v (cycleEdge (occs φ) o.val)+hit v (literalEdge (occs φ) o.val)+
          ∑ p : Fin (occs φ).length,if o.val<p.val ∧ (data φ).clause o=(data φ).clause p
            then hit v (3*o.val+2,3*p.val+2) else 0) := by
  classical
  unfold degree EncodedCNFIndependent.compile graph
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

theorem hit_pair_var {O : Nat} (a o : Fin O) (b : Bool) :
    hit (number (.inl (a,b))).val (pairEdge o.val)=(if o=a then 1 else 0) := by
  cases b <;> simp only [hit,number,pairEdge]
  all_goals try simp only [Fin.ext_iff]
  all_goals (split_ifs <;> omega)

theorem hit_cycle_false (φ : CNF Nat) (a o : Fin (occs φ).length) :
    hit (3*a.val) (cycleEdge (occs φ) o.val)=(if (data φ).next o=a then 1 else 0) := by
  unfold hit cycleEdge
  rw [nextOccurrence_eq]
  change (if 3*o.val+1=3*a.val then 1 else 0)+(if 3*((data φ).next o).val=3*a.val then 1 else 0)=_
  simp only [Fin.ext_iff]
  all_goals (split_ifs <;> omega)

theorem hit_cycle_true (φ : CNF Nat) (a o : Fin (occs φ).length) :
    hit (3*a.val+1) (cycleEdge (occs φ) o.val)=(if o=a then 1 else 0) := by
  unfold hit cycleEdge
  simp only [Fin.ext_iff]
  all_goals (split_ifs <;> omega)

theorem hit_literal_var (φ : CNF Nat) (a o : Fin (occs φ).length) (b : Bool) :
    hit (number (.inl (a,b))).val (literalEdge (occs φ) o.val)=
      (if o=a ∧ b=!(data φ).sign o then 1 else 0) := by
  have hs : ((occs φ).getD o.val (0,(0,false))).2.2=(data φ).sign o := by simp [data]
  cases b <;> cases h:(data φ).sign o <;> simp only [hit,number,literalEdge,hs,h,Bool.not_false,
    Bool.not_true,Bool.false_eq_true,Bool.true_eq_false,ite_false,ite_true,add_zero,and_false,and_true]
  all_goals try simp only [Fin.ext_iff]
  all_goals (split_ifs <;> omega)

theorem hit_clique_var {O : Nat} (a o p : Fin O) (b : Bool) :
    hit (number (.inl (a,b))).val (3*o.val+2,3*p.val+2)=0 := by
  cases b <;> simp only [hit,number]
  all_goals (split_ifs <;> omega)

theorem hit_pair_clause {O : Nat} (a o : Fin O) : hit (3*a.val+2) (pairEdge o.val)=0 := by
  dsimp [hit,pairEdge]; split_ifs <;> omega

theorem hit_cycle_clause (φ : CNF Nat) (a o : Fin (occs φ).length) :
    hit (3*a.val+2) (cycleEdge (occs φ) o.val)=0 := by
  dsimp [hit,cycleEdge]; split_ifs <;> omega

theorem hit_literal_clause (φ : CNF Nat) (a o : Fin (occs φ).length) :
    hit (3*a.val+2) (literalEdge (occs φ) o.val)=(if o=a then 1 else 0) := by
  unfold hit literalEdge
  cases h:((occs φ).getD o.val (0,(0,false))).2.2 <;> simp only [ite_true]
  all_goals try simp only [Fin.ext_iff]
  all_goals (split_ifs <;> omega)

theorem hit_clique_clause {O : Nat} (a o p : Fin O) :
    hit (3*a.val+2) (3*o.val+2,3*p.val+2)=
      (if o=a then 1 else 0)+(if p=a then 1 else 0) := by
  simp only [hit]
  simp only [Fin.ext_iff]
  all_goals (split_ifs <;> omega)

theorem degree_variable (φ : CNF Nat) (a : Fin (occs φ).length) (b : Bool) :
    degree (EncodedCNFIndependent.compile φ) (number (.inl (a,b))).val=
      2+(if b=!(data φ).sign a then 1 else 0) := by
  have hn : (∑ o : Fin (occs φ).length,if (data φ).next o=a then (1:Nat) else 0)=1 := by
    rw [Equiv.sum_comp (data φ).next (fun o => if o=a then (1:Nat) else 0)]
    simp
  rw [degree_formula]
  simp_rw [hit_pair_var,hit_literal_var,hit_clique_var]
  cases b <;> simp only [number]
  · simp_rw [hit_cycle_false]
    simp [Finset.sum_add_distrib,ite_and,hn]
  · simp_rw [hit_cycle_true]
    simp [Finset.sum_add_distrib,ite_and]

theorem clique_degree {O C : Nat} (D : Data O C) (a : Fin O) :
    (∑ o : Fin O,∑ p : Fin O,if o.val<p.val ∧ D.clause o=D.clause p then
      (if o=a then 1 else 0)+(if p=a then 1 else 0) else 0)=
      ((Finset.univ.filter (fun p => D.clause p=D.clause a)).erase a).card := by
  have ht (o p : Fin O) :
      (if o.val<p.val ∧ D.clause o=D.clause p then
        (if o=a then 1 else 0)+(if p=a then 1 else 0) else 0)=
      (if o=a then (if a.val<p.val ∧ D.clause a=D.clause p then 1 else 0) else 0)+
      (if p=a then (if o.val<a.val ∧ D.clause o=D.clause a then 1 else 0) else 0) := by
    by_cases ho:o=a <;> by_cases hp:p=a <;> simp [ho,hp]
  simp_rw [ht,Finset.sum_add_distrib]
  simp only [Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq',Finset.mem_univ,
    ite_true]
  rw [←Finset.sum_add_distrib]
  have he : (Finset.univ.filter (fun p => D.clause p=D.clause a)).erase a=
      Finset.univ.filter (fun p => p≠a ∧ D.clause p=D.clause a) := by ext; simp
  rw [he,Finset.card_eq_sum_ones,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p hp
  by_cases h:p=a
  · subst p; simp
  · have hv : p.val≠a.val := fun hh => h (Fin.ext hh)
    by_cases hc:D.clause p=D.clause a
    · rcases lt_or_gt_of_ne hv with hl|hl <;> simp [h,hc,hl,Nat.not_lt.mpr (Nat.le_of_lt hl)]
    · simp [h,hc,Ne.symm hc]

theorem degree_clause (φ : CNF Nat) (a : Fin (occs φ).length) :
    degree (EncodedCNFIndependent.compile φ) (3*a.val+2)=
      (φ.get ((data φ).clause a)).length := by
  rw [degree_formula]
  simp_rw [hit_pair_clause,hit_cycle_clause,hit_literal_clause,hit_clique_clause]
  simp only [zero_add,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [clique_degree]
  have hm : a∈Finset.univ.filter (fun p => (data φ).clause p=(data φ).clause a) := by simp
  have he := Finset.card_erase_of_mem hm
  have hp := Finset.card_pos.mpr ⟨a,hm⟩
  rw [←clause_fiber_card φ ((data φ).clause a)]
  omega

/-- Multiplicity-sensitive degree bound, including singleton-variable duplicate edges. -/
theorem degree_le_three (φ : CNF Nat) (hφ : ∀ c∈φ,c.length≤3)
    (v : Fin (3*(occs φ).length)) : degree (EncodedCNFIndependent.compile φ) v.val≤3 := by
  obtain ⟨w,rfl⟩ := (numbering (occs φ).length).surjective v
  rcases w with ⟨a,b⟩|a
  · change degree (EncodedCNFIndependent.compile φ) (number (.inl (a,b))).val≤3
    rw [degree_variable]; split_ifs <;> omega
  · change degree (EncodedCNFIndependent.compile φ) (3*a.val+2)≤3
    rw [degree_clause]
    exact hφ _ (List.get_mem _ _)

theorem edge_valid (φ : CNF Nat) (e : Edge) (he : e∈EncodedCNFIndependent.compile φ) :
    e.1<3*(occs φ).length ∧ e.2<3*(occs φ).length ∧ e.1≠e.2 := by
  obtain ⟨o,ho,he⟩ := (mem_graph _ _).mp he
  change o<(occs φ).length at ho
  rcases he with rfl|rfl|rfl|⟨p,hp,hop,hc,rfl⟩
  · dsimp [pairEdge]; omega
  · have hn := (nextEquiv (occs φ) ⟨o,ho⟩).isLt
    have he := nextOccurrence_eq (occs φ) ⟨o,ho⟩
    dsimp only at he
    dsimp [cycleEdge]
    rw [he]
    omega
  · dsimp [literalEdge]
    split_ifs <;> omega
  · change p<(occs φ).length at hp
    dsimp; omega

#print axioms degree_formula
#print axioms degree_variable
#print axioms degree_clause
#print axioms degree_le_three
#print axioms edge_valid
end SourceCountingReduction.CNFIndependentIncidence
