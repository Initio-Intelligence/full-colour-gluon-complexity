import GluonHardness.CNFIndependentGraph

/-! Exact clause-fibre cardinality used in the multiplicity-sensitive degree bound. -/
noncomputable section
namespace SourceCountingReduction.CNFIndependentDegree
open Cslib.Logic.PL CNFIndependentKernel CNFIndependentFormula CNFIndependentGraph

theorem label_count (φ : CNF Nat) (c : Nat) (l : List Nat) (hl : l.Nodup) :
    (l.flatMap (fun j => (φ.getD j []).map (fun a => (j,a)))).countP
      (fun a => decide (a.1=c)) = if c∈l then (φ.getD c []).length else 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have hn := List.nodup_cons.mp hl
    have hh := ih hn.2
    simp only [List.flatMap_cons,List.countP_append,List.countP_map,Function.comp_def]
    rw [hh]
    by_cases h : a=c
    · subst a
      simp only [decide_true,List.countP_true,List.mem_cons,true_or,ite_true]
      rw [ite_eq_right hn.1,Nat.add_zero]
    · simp only [h,decide_false,List.countP_false,Function.const_apply,Nat.zero_add,
        List.mem_cons,Ne.symm h,false_or]

theorem clause_fiber_card (φ : CNF Nat) (c : Fin φ.length) :
    (Finset.univ.filter (fun o => (data φ).clause o=c)).card=(φ.get c).length := by
  let os := occs φ
  have hg : (List.finRange os.length).map os.get=os := by
    apply List.ext_getElem <;> simp
  have hf := (List.nodup_finRange os.length).card_eq_countP
    (P:=fun o : Fin os.length => (os.get o).1=c.val)
  have he : (fun o : Fin os.length => (data φ).clause o=c) =
      (fun o => (os.get o).1=c.val) := by
    funext o; apply propext; exact Fin.ext_iff
  have hfilter : (Finset.univ.filter (fun o => (data φ).clause o=c))=
      (Finset.univ.filter (fun o : Fin os.length => (os.get o).1=c.val)) := by
    ext o; simp only [Finset.mem_filter,Finset.mem_univ,true_and]; exact congrFun he o |> Iff.of_eq
  rw [hfilter]
  have hu : (List.finRange os.length).toFinset=Finset.univ := by ext; simp
  rw [hu] at hf
  rw [hf]
  have hc := congrArg (List.countP (fun a : EncodedCNFIndependent.Occurrence => decide (a.1=c.val))) hg
  rw [List.countP_map] at hc
  simp only [Function.comp_def] at hc
  change ((List.finRange os.length).countP (fun o => decide ((os.get o).1=c.val)))=_
  rw [hc]
  have hh := label_count φ c.val (List.range φ.length) List.nodup_range
  simpa [os,occs,EncodedCNFIndependent.occurrences,c.isLt] using hh

#print axioms label_count
#print axioms clause_fiber_card
end SourceCountingReduction.CNFIndependentDegree
