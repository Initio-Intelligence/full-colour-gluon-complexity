import GluonHardness.CNFOccurrenceCycles

/-! The occurrence-cycle kernel instantiated by the literal occurrences of a CNF. -/
noncomputable section
namespace SourceCountingReduction.CNFIndependentFormula
open Cslib.Logic.PL CNFIndependentKernel CNFOccurrenceCycles
abbrev occs := EncodedCNFIndependent.occurrences

theorem mem_occs (φ : CNF Nat) (c : Nat) (l : Literal Nat) :
    (c,l)∈occs φ ↔ c<φ.length ∧ l∈φ.getD c [] := by
  simp only [occs,EncodedCNFIndependent.occurrences,List.mem_flatMap,List.mem_range,List.mem_map]
  constructor
  · rintro ⟨j,hj,a,ha,h⟩
    cases h
    exact ⟨hj,ha⟩
  · rintro ⟨hc,hl⟩
    exact ⟨c,hc,l,hl,rfl⟩

def clauseOf (φ : CNF Nat) (o : Fin (occs φ).length) : Fin φ.length :=
  ⟨((occs φ).get o).1,((mem_occs φ _ _).mp (List.get_mem _ _)).1⟩

def data (φ : CNF Nat) : Data (occs φ).length φ.length where
  clause := clauseOf φ
  var := varOf (occs φ)
  sign o := ((occs φ).get o).2.2
  next := nextEquiv (occs φ)
  variable_next := var_next (occs φ)
  same_variable_cycle := same_variable_cycle (occs φ)

theorem data_satisfiable (φ : CNF Nat) : Satisfiable (data φ) ↔ φ.Satisfiable := by
  constructor
  · rintro ⟨σ,hσ⟩
    refine ⟨σ,(CNF.eval_eq_true_iff σ φ).mpr ?_⟩
    intro c hc
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp hc
    obtain ⟨o,ho,hs⟩ := hσ i
    have hv : ((occs φ).get o).1=i.val := congrArg Fin.val ho
    have hm := ((mem_occs φ _ _).mp (List.get_mem (occs φ) o)).2
    rw [hv] at hm
    have hic : φ.getD i.val []=c := by rw [List.getD_eq_getElem _ _ i.isLt]; exact hi
    rw [hic] at hm
    exact (Clause.eval_eq_true_iff σ c).mpr ⟨((occs φ).get o).2,hm,hs⟩
  · rintro ⟨σ,hσ⟩
    refine ⟨σ,?_⟩
    intro c
    have hc : (φ.getD c.val []).eval σ=true := by
      apply (CNF.eval_eq_true_iff σ φ).mp hσ
      rw [List.getD_eq_getElem _ _ c.isLt]
      exact List.getElem_mem _
    obtain ⟨l,hl,hs⟩ := (Clause.eval_eq_true_iff σ _).mp hc
    have hm := (mem_occs φ c.val l).mpr ⟨c.isLt,hl⟩
    obtain ⟨o,ho⟩ := List.mem_iff_get.mp hm
    refine ⟨o,?_,?_⟩
    · apply Fin.ext
      change ((occs φ).get o).1=c.val
      rw [ho]
    · change σ ((occs φ).get o).2.1=((occs φ).get o).2.2
      rw [ho]
      exact hs

theorem threshold_equivalence (φ : CNF Nat) :
    (∃ s,Independent (data φ) s ∧ EncodedCNFIndependent.threshold φ≤size s) ↔ φ.Satisfiable :=
  (CNFIndependentKernel.threshold_equivalence (data φ)).trans (data_satisfiable φ)

#print axioms mem_occs
#print axioms data_satisfiable
#print axioms threshold_equivalence
end SourceCountingReduction.CNFIndependentFormula
