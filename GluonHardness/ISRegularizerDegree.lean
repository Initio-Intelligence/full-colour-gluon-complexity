import GluonHardness.ISRegularizerSemantics

/-! Exact edge-incidence degree three after deficit completion. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace SourceCountingReduction.ISRegularizerDegree
open scoped BigOperators
open EncodedCNFIndependent EncodedISRegularizer ISRegularizerSemantics CNFIndependentIncidence

theorem degree_append (a b : List Edge) (v : Nat) : degree (a++b) v=degree a v+degree b v := by
  simp [degree]

theorem degree_gadget_old (N v d a : Nat) (ha : a<N) :
    degree (gadgetEdges N v d) a=if v=a then 1 else 0 := by
  have hn (j : Nat) : N+5*d+j≠a := by omega
  have hn0 : N+5*d≠a := by omega
  simp [degree,gadgetEdges,localEdges,hit,hn,hn0]

theorem degree_gadget_new (N v d e : Nat) (hv : v<N) (a : Fin 5) :
    degree (gadgetEdges N v e) (N+5*d+a.val)=if e=d then 3 else 0 := by
  have hv' : v≠N+5*d+a.val := by omega
  have hv0 : v≠N+5*d := by omega
  have hvj (j : Nat) : v≠N+5*d+j := by omega
  by_cases h:e=d
  · subst e
    fin_cases a <;> simp [degree,gadgetEdges,localEdges,hit,hv0,hvj]
  · have hn (j : Nat) (hj : j<5) : N+5*e+j≠N+5*d+a.val := by omega
    have hn0 : N+5*e≠N+5*d+a.val := by omega
    simp [degree,gadgetEdges,localEdges,hit,hv',h,hn0,hn 1 (by omega),
      hn 2 (by omega),hn 3 (by omega),hn 4 (by omega)]

theorem deficit_count_aux (es : List Edge) (v : Nat) (l : List Nat) (hl : l.Nodup) :
    (l.flatMap (fun a=>List.replicate (3-edgeDegree es a) a)).countP (fun a=>decide (a=v))=
      if v∈l then 3-edgeDegree es v else 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have hn := List.nodup_cons.mp hl
    simp only [List.flatMap_cons,List.countP_append,List.countP_replicate,decide_eq_true_eq]
    rw [ih hn.2]
    by_cases h:a=v
    · subst a; simp [hn.1]
    · simp [h,Ne.symm h]

theorem deficit_count (N : Nat) (es : List Edge) (v : Fin N) :
    (deficits N es).countP (fun a=>decide (a=v.val))=3-edgeDegree es v.val := by
  have h := deficit_count_aux es v.val (List.range N) List.nodup_range
  simpa [deficits,v.isLt] using h

theorem count_eq_sum {α : Type} (l : List α) (p : α → Bool) :
    l.countP p=(l.map (fun a=>if p a then 1 else 0)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h:p a <;> simp [h,ih,Nat.add_comm]

theorem graph_degree (N : Nat) (es : List Edge) (v : Nat) :
    degree (EncodedISRegularizer.graph N es) v=degree es v+
      ∑ d : Fin (deficits N es).length,degree (gadgetEdges N (attach N es d).val d.val) v := by
  rw [EncodedISRegularizer.graph,degree_append]
  congr 1
  unfold degree
  rw [sum_flatMap,sum_range]
  apply Finset.sum_congr rfl
  intro d hd
  rw [List.getD_eq_getElem _ _ d.isLt]
  rfl

theorem degree_old (N : Nat) (es : List Edge) (v : Fin N)
    (hv : degree es v.val≤3) : degree (EncodedISRegularizer.graph N es) v.val=3 := by
  rw [graph_degree]
  simp_rw [degree_gadget_old _ _ _ _ v.isLt]
  have hg : (List.finRange (deficits N es).length).map (deficits N es).get=deficits N es := by
    apply List.ext_getElem <;> simp
  have hc := deficit_count N es v
  rw [count_eq_sum,←hg,List.map_map,←List.ofFn_eq_map,Fin.sum_ofFn] at hc
  simp only [Function.comp_apply,decide_eq_true_eq] at hc
  change (∑d : Fin (deficits N es).length,if (attach N es d).val=v.val then (1:Nat) else 0)=_ at hc
  rw [hc,edgeDegree_eq]
  omega

theorem degree_original_new (N : Nat) (es : List Edge) (h : Valid N es) (v : Nat) (hv : N≤v) :
    degree es v=0 := by
  unfold degree
  apply List.sum_eq_zero
  intro a ha
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp ha
  have he' := h e he
  simp [hit,show e.1≠v by omega,show e.2≠v by omega]

theorem degree_new (N : Nat) (es : List Edge) (h : Valid N es)
    (d : Fin (deficits N es).length) (a : Fin 5) :
    degree (EncodedISRegularizer.graph N es) (N+5*d.val+a.val)=3 := by
  rw [graph_degree,degree_original_new N es h _ (by omega),zero_add]
  simp_rw [degree_gadget_new _ _ _ _ (attach N es _).isLt]
  simp only [←Fin.ext_iff,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

theorem degree_three (N : Nat) (es : List Edge) (h : Valid N es)
    (hdeg : ∀v : Fin N,degree es v.val≤3) (v : Fin (N+5*(deficits N es).length)) :
    degree (EncodedISRegularizer.graph N es) v.val=3 := by
  obtain ⟨w,rfl⟩ := (numbering N (deficits N es).length).surjective v
  rcases w with a|⟨d,a⟩
  · exact degree_old N es a (hdeg a)
  · exact degree_new N es h d a

theorem local_no_loops : ∀e∈IndependentSetRegularizer.edges,e.1≠e.2 := by decide +kernel

theorem valid_graph (N : Nat) (es : List Edge) (h : Valid N es) :
    Valid (N+5*(deficits N es).length) (EncodedISRegularizer.graph N es) := by
  intro e he
  rcases List.mem_append.mp he with he|he
  · have hh := h e he
    exact ⟨by omega,by omega,hh.2.2⟩
  · obtain ⟨d,hd,he⟩ := List.mem_flatMap.mp he
    have hd' := List.mem_range.mp hd
    rcases List.mem_append.mp he with he|he
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
      rw [localEdges_eq] at ha
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
      have hb' : b.1.val≠b.2.val := fun hh=>local_no_loops b hb (Fin.ext hh)
      dsimp
      exact ⟨by omega,by omega,by omega⟩
    · have he' : e=((deficits N es).getD d 0,N+5*d) := by simpa using he
      rw [he']
      have hv := (attach N es ⟨d,hd'⟩).isLt
      dsimp [attach] at hv
      rw [List.getD_eq_getElem _ _ hd']
      dsimp
      exact ⟨by omega,by omega,by omega⟩

#print axioms degree_old
#print axioms degree_new
#print axioms degree_three
#print axioms valid_graph
end SourceCountingReduction.ISRegularizerDegree
