import GluonHardness.CNFIndependentFormula

/-! The literal numbered edge list, rather than an assumed graph interface. -/
noncomputable section
namespace SourceCountingReduction.CNFIndependentGraph
open Cslib.Logic.PL CNFIndependentKernel CNFIndependentFormula EncodedCNFIndependent

def number {O : Nat} : Vertex O → Fin (3*O)
  | .inl (o,false) => ⟨3*o.val,by omega⟩
  | .inl (o,true) => ⟨3*o.val+1,by omega⟩
  | .inr o => ⟨3*o.val+2,by omega⟩

def decode {O : Nat} (v : Fin (3*O)) : Vertex O :=
  let o : Fin O := ⟨v.val/3,by omega⟩
  if v.val%3=0 then .inl (o,false)
  else if v.val%3=1 then .inl (o,true) else .inr o

def numbering (O : Nat) : Vertex O ≃ Fin (3*O) where
  toFun := number
  invFun := decode
  left_inv := by
    intro v
    rcases v with ⟨o,b⟩|o
    · cases b <;> simp [decode,number]
      apply Fin.ext; dsimp; omega
    · simp [decode,number]; apply Fin.ext; dsimp; omega
  right_inv := by
    intro v
    apply Fin.ext
    unfold decode
    split
    · simp only [number]; omega
    · split
      · simp only [number]; omega
      · simp only [number]; omega

def EdgeIndependent (edges : List Edge) (s : Nat → Bool) : Prop :=
  ∀ e∈edges,¬(s e.1=true ∧ s e.2=true)

def selection {O : Nat} (s : Nat → Bool) : Vertex O → Bool := fun v => s (number v).val

theorem mem_graph (os : List Occurrence) (e : Edge) : e∈graph os ↔
    ∃ o,o<os.length ∧ (e=pairEdge o ∨ e=cycleEdge os o ∨ e=literalEdge os o ∨
      ∃ p,p<os.length ∧ o<p ∧ (os.getD o (0,(0,false))).1=(os.getD p (0,(0,false))).1 ∧
        e=(3*o+2,3*p+2)) := by
  simp only [graph,List.mem_flatMap,List.mem_range,List.mem_append,List.mem_cons,List.not_mem_nil,
    or_false,clauseEdges,List.mem_map,List.mem_filter,decide_eq_true_eq]
  aesop

theorem independent_iff (φ : CNF Nat) (s : Nat → Bool) :
    EdgeIndependent (EncodedCNFIndependent.compile φ) s ↔ Independent (data φ) (selection s) := by
  have pair (o : Fin (occs φ).length) : pairEdge o.val∈EncodedCNFIndependent.compile φ :=
    (mem_graph _ _).mpr ⟨o.val,o.isLt,Or.inl rfl⟩
  have cyc (o : Fin (occs φ).length) : cycleEdge (occs φ) o.val∈EncodedCNFIndependent.compile φ :=
    (mem_graph _ _).mpr ⟨o.val,o.isLt,Or.inr (Or.inl rfl)⟩
  have lit (o : Fin (occs φ).length) : literalEdge (occs φ) o.val∈EncodedCNFIndependent.compile φ :=
    (mem_graph _ _).mpr ⟨o.val,o.isLt,Or.inr (Or.inr (Or.inl rfl))⟩
  constructor
  · intro h
    refine ⟨?_,?_,?_,?_⟩
    · intro o; exact h _ (pair o)
    · intro o
      have hh := h _ (cyc o)
      simpa [cycleEdge,CNFOccurrenceCycles.nextOccurrence_eq,selection,number,data] using hh
    · intro o p hn hc
      have he : ((occs φ).get o).1=((occs φ).get p).1 := congrArg Fin.val hc
      have edge (a b : Fin (occs φ).length) (hab : a.val<b.val)
          (he : ((occs φ).get a).1=((occs φ).get b).1) :
          (3*a.val+2,3*b.val+2)∈EncodedCNFIndependent.compile φ := by
        apply (mem_graph _ _).mpr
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
    obtain ⟨o,ho,he⟩ := (mem_graph _ _).mp he
    let a : Fin (occs φ).length := ⟨o,ho⟩
    rcases he with rfl|rfl|rfl|⟨p,hp,hop,hc,rfl⟩
    · exact h.1 a
    · change ¬(s (3*a.val+1)=true ∧ s (3*nextOccurrence (occs φ) a.val)=true)
      simpa [selection,number,data,cycleEdge,CNFOccurrenceCycles.nextOccurrence_eq] using h.2.1 a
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

def selectedCount (N : Nat) (s : Nat → Bool) : Nat :=
  Fintype.card {v : Fin N // s v.val=true}

def selectedEquiv {O : Nat} (s : Nat → Bool) :
    {v : Vertex O // selection s v=true} ≃ {v : Fin (3*O) // s v.val=true} where
  toFun v := ⟨number v.val,v.property⟩
  invFun v := ⟨(numbering O).symm v.val,by
    change s ((numbering O) ((numbering O).symm v.val)).val=true
    simpa using v.property⟩
  left_inv v := Subtype.ext ((numbering O).symm_apply_apply v.val)
  right_inv v := Subtype.ext ((numbering O).apply_symm_apply v.val)

theorem size_eq_count {O : Nat} (s : Nat → Bool) :
    size (selection (O:=O) s)=selectedCount (3*O) s := by
  have h := Fintype.card_congr (Equiv.subtypeSum (p:=fun v : Vertex O => selection s v=true))
  rw [Fintype.card_sum] at h
  exact h.symm.trans (Fintype.card_congr (selectedEquiv s))

theorem selection_surjective (O : Nat) : Function.Surjective (selection (O:=O)) := by
  intro s
  refine ⟨fun n => if h:n<3*O then s ((numbering O).symm ⟨n,h⟩) else false,?_⟩
  funext v
  change (if h:(number v).val<3*O then s ((numbering O).symm ⟨(number v).val,h⟩) else false)=s v
  simp only [dite_eq_left (number v).isLt]
  exact congrArg s ((numbering O).symm_apply_apply v)

/-- Ordinary vertex-count threshold on the literal executable edge list. -/
theorem compiled_threshold (φ : CNF Nat) :
    (∃ s : Nat → Bool, EdgeIndependent (EncodedCNFIndependent.compile φ) s ∧
      EncodedCNFIndependent.threshold φ≤selectedCount (3*(occs φ).length) s) ↔ φ.Satisfiable := by
  rw [←CNFIndependentFormula.threshold_equivalence]
  constructor
  · rintro ⟨s,hs,hk⟩
    exact ⟨selection s,(independent_iff φ s).mp hs,by simpa only [size_eq_count] using hk⟩
  · rintro ⟨s,hs,hk⟩
    obtain ⟨t,ht⟩ := selection_surjective (occs φ).length s
    refine ⟨t,(independent_iff φ t).mpr (ht ▸ hs),?_⟩
    rw [←size_eq_count,ht]
    exact hk

#print axioms numbering
#print axioms independent_iff
#print axioms compiled_threshold
end SourceCountingReduction.CNFIndependentGraph
