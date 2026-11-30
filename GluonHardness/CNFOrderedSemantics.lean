import GluonHardness.EncodedOrderedCNF
import GluonHardness.CNFIndependentGraph

/-! A supplied table must certify one variable-preserving cycle per variable.
No drawing, planarity or successor certificate is assumed to be produced here. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace SourceCountingReduction.CNFOrderedSemantics
open Cslib.Logic.PL EncodedCNFIndependent CNFIndependentKernel CNFIndependentFormula CNFIndependentGraph

structure Certificate (φ : CNF Nat) (table : List Nat) where
  length_eq : table.length=(occs φ).length
  next : Equiv.Perm (Fin (occs φ).length)
  lookup : ∀o : Fin (occs φ).length,table.getD o.val 0=(next o).val
  variable_next : ∀o,CNFOccurrenceCycles.varOf (occs φ) (next o)=CNFOccurrenceCycles.varOf (occs φ) o
  same_variable_cycle : ∀o p,CNFOccurrenceCycles.varOf (occs φ) o=CNFOccurrenceCycles.varOf (occs φ) p → next.SameCycle o p

def data {φ : CNF Nat} {table : List Nat} (C : Certificate φ table) : Data (occs φ).length φ.length where
  clause := clauseOf φ
  var := CNFOccurrenceCycles.varOf (occs φ)
  sign o := ((occs φ).get o).2.2
  next := C.next
  variable_next := C.variable_next
  same_variable_cycle := C.same_variable_cycle

theorem mem_graph (os : List Occurrence) (table : List Nat) (e : Edge) : e∈EncodedOrderedCNF.graph os table ↔
    ∃ o,o<os.length ∧ (e=pairEdge o ∨ e=EncodedOrderedCNF.cycleEdge table o ∨ e=literalEdge os o ∨
      ∃ p,p<os.length ∧ o<p ∧ (os.getD o (0,(0,false))).1=(os.getD p (0,(0,false))).1 ∧
        e=(3*o+2,3*p+2)) := by
  simp only [EncodedOrderedCNF.graph,List.mem_flatMap,List.mem_range,List.mem_append,List.mem_cons,List.not_mem_nil,
    or_false,clauseEdges,List.mem_map,List.mem_filter,decide_eq_true_eq]
  aesop

theorem independent_iff {φ : CNF Nat} {table : List Nat} (C : Certificate φ table) (s : Nat → Bool) :
    EdgeIndependent (EncodedOrderedCNF.graph (occs φ) table) s ↔ Independent (data C) (selection s) := by
  have pair (o : Fin (occs φ).length) : pairEdge o.val∈EncodedOrderedCNF.graph (occs φ) table :=
    (mem_graph _ _ _).mpr ⟨o.val,o.isLt,Or.inl rfl⟩
  have cyc (o : Fin (occs φ).length) : EncodedOrderedCNF.cycleEdge table o.val∈EncodedOrderedCNF.graph (occs φ) table :=
    (mem_graph _ _ _).mpr ⟨o.val,o.isLt,Or.inr (Or.inl rfl)⟩
  have lit (o : Fin (occs φ).length) : literalEdge (occs φ) o.val∈EncodedOrderedCNF.graph (occs φ) table :=
    (mem_graph _ _ _).mpr ⟨o.val,o.isLt,Or.inr (Or.inr (Or.inl rfl))⟩
  constructor
  · intro h
    refine ⟨?_,?_,?_,?_⟩
    · intro o; exact h _ (pair o)
    · intro o
      have hh := h _ (cyc o)
      unfold EncodedOrderedCNF.cycleEdge at hh
      rw [C.lookup] at hh
      simpa [selection,number,data] using hh
    · intro o p hn hc
      have he : ((occs φ).get o).1=((occs φ).get p).1 := congrArg Fin.val hc
      have edge (a b : Fin (occs φ).length) (hab : a.val<b.val)
          (he : ((occs φ).get a).1=((occs φ).get b).1) :
          (3*a.val+2,3*b.val+2)∈EncodedOrderedCNF.graph (occs φ) table := by
        apply (mem_graph _ _ _).mpr
        refine ⟨a.val,a.isLt,Or.inr (Or.inr (Or.inr ⟨b.val,b.isLt,hab,?_,rfl⟩))⟩
        simpa [List.getD_eq_getElem _ _ a.isLt,List.getD_eq_getElem _ _ b.isLt] using he
      rcases lt_or_gt_of_ne (fun hv => hn (Fin.ext hv)) with hl|hl
      · exact h _ (edge o p hl he)
      · intro hs; exact h _ (edge p o hl he.symm) ⟨hs.2,hs.1⟩
    · intro o
      have hh := h _ (lit o)
      simp only [literalEdge,List.getD_eq_getElem _ _ o.isLt] at hh
      change ¬(s (3*o.val+2)=true ∧ selection s (.inl (o,!((occs φ).get o).2.2))=true)
      cases hs : ((occs φ).get o).2.2 <;> simpa [selection,number,←List.get_eq_getElem,hs] using hh
  · intro h e he
    obtain ⟨o,ho,he⟩ := (mem_graph _ _ _).mp he
    let a : Fin (occs φ).length := ⟨o,ho⟩
    rcases he with rfl|rfl|rfl|⟨p,hp,hop,hc,rfl⟩
    · exact h.1 a
    · change ¬(s (3*a.val+1)=true ∧ s (3*table.getD a.val 0)=true)
      rw [C.lookup a]
      exact h.2.1 a
    · have hh := h.2.2.2 a
      change ¬(s (3*o+2)=true ∧ s (3*o+(if ((occs φ).getD o (0,(0,false))).2.2 then 0 else 1))=true)
      rw [List.getD_eq_getElem _ _ ho]
      cases hs : ((occs φ).get a).2.2 <;> simpa [selection,number,data,←List.get_eq_getElem,hs,a] using hh
    · let b : Fin (occs φ).length := ⟨p,hp⟩
      apply h.2.2.1 a b (by intro hh; have := congrArg Fin.val hh; dsimp [a,b] at this; omega)
      apply Fin.ext
      change ((occs φ).getD o (0,(0,false))).1=((occs φ).getD p (0,(0,false))).1 at hc
      rw [List.getD_eq_getElem _ _ ho,List.getD_eq_getElem _ _ hp] at hc
      exact hc

theorem data_satisfiable {φ : CNF Nat} {table : List Nat} (C : Certificate φ table) :
    Satisfiable (data C) ↔ φ.Satisfiable := CNFIndependentFormula.data_satisfiable φ

theorem compiled_threshold {φ : CNF Nat} {table : List Nat} (C : Certificate φ table) :
    (∃s : Nat → Bool,EdgeIndependent (EncodedOrderedCNF.compile (φ,table)).2.1 s ∧
      (EncodedOrderedCNF.compile (φ,table)).2.2≤selectedCount (EncodedOrderedCNF.compile (φ,table)).1 s) ↔
      φ.Satisfiable := by
  rw [←data_satisfiable C,←CNFIndependentKernel.threshold_equivalence (data C)]
  constructor
  · rintro ⟨s,hs,hk⟩
    change (occs φ).length+φ.length≤selectedCount (3*(occs φ).length) s at hk
    exact ⟨selection s,(independent_iff C s).mp hs,by simpa only [size_eq_count] using hk⟩
  · rintro ⟨s,hs,hk⟩
    obtain ⟨t,ht⟩ := selection_surjective (occs φ).length s
    refine ⟨t,(independent_iff C t).mpr (ht ▸ hs),?_⟩
    change EncodedCNFIndependent.threshold φ≤selectedCount (3*(occs φ).length) t
    rw [←size_eq_count,ht]
    exact hk

#print axioms independent_iff
#print axioms compiled_threshold
end SourceCountingReduction.CNFOrderedSemantics
