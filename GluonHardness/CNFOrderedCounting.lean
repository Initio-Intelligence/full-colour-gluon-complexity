import GluonHardness.CNFIndependentCounting
import GluonHardness.CNFOrderedSemantics
import GluonHardness.ExactOneToOrdinarySATCounting
import Mathlib.Data.Fintype.Fin

/-! Position-sensitive counting for the literal supplied-order compiler. -/
noncomputable section
namespace SourceCountingReduction.CNFOrderedCounting
open Cslib.Logic.PL CNFIndependentKernel CNFIndependentCounting CNFIndependentFormula
open scoped BigOperators

 theorem card_get_pred {α : Type*} (xs : List α) (p : α → Bool) :
    Fintype.card {i : Fin xs.length // p (xs.get i)=true}=xs.countP p := by
  classical
  rw [Fintype.card_subtype]
  induction xs with
  | nil => simp
  | cons a xs ih =>
    change (Finset.univ.filter (fun i : Fin (xs.length+1)=>p ((a::xs).get i)=true)).card=_
    rw [Fin.card_filter_univ_succ']
    simp only [List.get_eq_getElem] at ih ⊢
    simp only [Fin.val_zero,Fin.val_succ,List.getElem_cons_zero,List.getElem_cons_succ,List.countP_cons]
    rw [ih]
    by_cases h : p a=true <;> simp [h,Nat.add_comm]


 theorem occurrence_count (φ : CNF Nat) (c : Fin φ.length) (p : Literal Nat → Bool) :
    (occs φ).countP (fun x=>decide (x.1=c.val) && p x.2)=(φ.get c).countP p := by
  unfold occs EncodedCNFIndependent.occurrences
  rw [List.countP_flatMap]
  have hm : (fun j => ((φ.getD j []).map (fun l=>(j,l))).countP
      (fun x=>decide (x.1=c.val) && p x.2)) =
      (fun j=>if j=c.val then (φ.get c).countP p else 0) := by
    funext j
    by_cases h : j=c.val
    · subst j
      simp [List.getD_eq_getElem _ _ c.isLt,Function.comp_def]
    · simp [h,Function.comp_def]
  change ((List.range φ.length).map (fun j => ((φ.getD j []).map (fun l=>(j,l))).countP
      (fun x=>decide (x.1=c.val) && p x.2))).sum=_
  rw [hm]
  simp [←List.sum_toFinset, List.nodup_range, c.isLt]

variable {φ : CNF Nat} {table : List Nat} (C : CNFOrderedSemantics.Certificate φ table)

theorem mem_vars_occurrence (v : Nat) :
    v∈φ.vars ↔ ∃o : Fin (occs φ).length,CNFOccurrenceCycles.varOf (occs φ) o=v := by
  rw [CNF.mem_vars]
  constructor
  · rintro ⟨c,hc,b,hb⟩
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp hc
    have hm : (i.val,(v,b))∈occs φ := (mem_occs φ _ _).mpr ⟨i.isLt,by
      rw [List.getD_eq_getElem _ _ i.isLt,←List.get_eq_getElem,hi]
      exact hb⟩
    obtain ⟨o,ho⟩ := List.mem_iff_get.mp hm
    exact ⟨o,by change ((occs φ).get o).2.1=v; rw [ho]⟩
  · rintro ⟨o,ho⟩
    obtain ⟨hi,hl⟩ := (mem_occs φ _ _).mp (List.get_mem (occs φ) o)
    refine ⟨φ.getD ((occs φ).get o).1 [],?_,((occs φ).get o).2.2,?_⟩
    · rw [List.getD_eq_getElem _ _ hi]
      exact List.getElem_mem _
    · simpa only [CNFOccurrenceCycles.varOf] using ho ▸ hl

def ofAssignment (σ : Nat → Bool) : Assignment (CNFOrderedSemantics.data C) :=
  ⟨fun o=>σ (CNFOccurrenceCycles.varOf (occs φ) o),fun _ _ h=>congrArg σ h⟩

def extend (τ : Assignment (CNFOrderedSemantics.data C)) (v : Nat) : Bool :=
  decide (∃o : Fin (occs φ).length,CNFOccurrenceCycles.varOf (occs φ) o=v ∧ τ.val o=true)

theorem extend_lookup (τ : Assignment (CNFOrderedSemantics.data C)) (o : Fin (occs φ).length) :
    extend C τ (CNFOccurrenceCycles.varOf (occs φ) o)=τ.val o := by
  apply Bool.eq_iff_iff.mpr
  simp only [extend,decide_eq_true_eq]
  constructor
  · rintro ⟨p,hp,ht⟩
    exact (τ.property p o hp).symm.trans ht
  · intro h
    exact ⟨o,rfl,h⟩

theorem ofAssignment_extend (τ : Assignment (CNFOrderedSemantics.data C)) :
    ofAssignment C (extend C τ)=τ := by
  apply Subtype.ext
  funext o
  exact extend_lookup C τ o

theorem ofAssignment_eq (σ τ : Nat → Bool) :
    ofAssignment C σ=ofAssignment C τ ↔ ∀v∈φ.vars,σ v=τ v := by
  constructor
  · intro h v hv
    obtain ⟨o,rfl⟩ := (mem_vars_occurrence v).mp hv
    exact congrFun (congrArg Subtype.val h) o
  · intro h
    apply Subtype.ext
    funext o
    exact h _ ((mem_vars_occurrence _).mpr ⟨o,rfl⟩)

theorem true_fibre_card (σ : Nat → Bool) (c : Fin φ.length) :
    Fintype.card {o : Fin (occs φ).length //
      (CNFOrderedSemantics.data C).clause o=c ∧ (ofAssignment C σ).val o=(CNFOrderedSemantics.data C).sign o}
      =(φ.get c).countP (Literal.eval σ) := by
  have hp (o : Fin (occs φ).length) :
      ((CNFOrderedSemantics.data C).clause o=c ∧ (ofAssignment C σ).val o=(CNFOrderedSemantics.data C).sign o) ↔
      (decide (((occs φ).get o).1=c.val) && Literal.eval σ ((occs φ).get o).2)=true := by
    simp only [Bool.and_eq_true,decide_eq_true_eq,Literal.eval,beq_iff_eq]
    exact and_congr Fin.ext_iff Iff.rfl
  rw [Fintype.card_congr (Equiv.subtypeEquivRight hp)]
  exact (card_get_pred (occs φ) (fun x=>decide (x.1=c.val) && Literal.eval σ x.2)).trans
    (occurrence_count φ c (Literal.eval σ))

theorem cardinality_weight :
    Fintype.card (Saturated (CNFOrderedSemantics.data C))=
      ∑τ : Assignment (CNFOrderedSemantics.data C),
        ExactOneToOrdinarySATCounting.witnessWeight φ (extend C τ) := by
  rw [cardinality]
  apply Finset.sum_congr rfl
  intro τ hτ
  calc
    _ = ∏c : Fin φ.length,(φ.get c).countP (Literal.eval (extend C τ)) := by
      apply Finset.prod_congr rfl
      intro c hc
      simpa only [ofAssignment_extend] using true_fibre_card C (extend C τ) c
    _ = _ := by simpa [ExactOneToOrdinarySATCounting.witnessWeight] using
      (Fin.prod_univ_fun_getElem φ (fun c=>c.countP (Literal.eval (extend C τ))))

theorem compiled_cardinality (ψ : CNF Nat) (hψ : ∀c∈ψ,c.length=3)
    {t : List Nat} (C : CNFOrderedSemantics.Certificate (ExactOneToOrdinarySAT.compile ψ) t) :
    Fintype.card (Saturated (CNFOrderedSemantics.data C))=2^ψ.length*ψ.oneModelCount := by
  classical
  let P := fun τ : Assignment (CNFOrderedSemantics.data C)=>CNF.evalOne (extend C τ) ψ=true
  have hf (σ ρ : Nat → Bool) : ofAssignment C σ=ofAssignment C ρ ↔ ∀v∈ψ.vars,σ v=ρ v := by
    simpa only [ExactOneToOrdinarySATCounting.mem_compile_vars ψ hψ] using ofAssignment_eq C σ ρ
  have hP (τ : Assignment (CNFOrderedSemantics.data C)) :
      P τ ↔ ∃σ,CNF.evalOne σ ψ=true ∧ ofAssignment C σ=τ := by
    constructor
    · intro h
      exact ⟨extend C τ,h,ofAssignment_extend C τ⟩
    · rintro ⟨σ,hs,hσ⟩
      have he : ∀v∈ψ.vars,extend C τ v=σ v :=
        (hf _ _).mp ((ofAssignment_extend C τ).trans hσ.symm)
      exact (CNF.evalOne_congr he).trans hs
  have hm := CNF.oneModelCount_eq_card_filter (φ:=ψ) (ofAssignment C) P
    (fun σ ρ _ _=>hf σ ρ) hP
  rw [cardinality_weight]
  simp_rw [ExactOneToOrdinarySATCounting.witnessWeight_compile ψ hψ]
  rw [hm]
  change (∑τ : Assignment (CNFOrderedSemantics.data C),if P τ then 2^ψ.length else 0)=_
  rw [←Finset.sum_filter]
  simp [Nat.mul_comm]

#print axioms compiled_cardinality
end SourceCountingReduction.CNFOrderedCounting
