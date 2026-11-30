import GluonHardness.ClauseRibbonOccurrence

/-! Global occurrence bookkeeping for the literal four-clause compiler.
Clause indices are shifted by four per source clause, and every source literal
position has exactly the three strands enumerated in ClauseRibbonOccurrence. -/
namespace SourceCountingReduction.ClauseRibbon
open Cslib.Logic.PL

def indexedOccurrences {α : Type*} (φ : List (List α)) : List (Nat × α) :=
  (List.range φ.length).flatMap (fun c => (φ.getD c []).map (fun l => (c,l)))

theorem indexedOccurrences_cons {α : Type*} (c : List α) (φ : List (List α)) :
    indexedOccurrences (c::φ) = c.map (fun l=>(0,l)) ++
      (indexedOccurrences φ).map (fun o=>(o.1+1,o.2)) := by
  simp [indexedOccurrences,List.range_succ_eq_map,List.flatMap_map,
    List.map_flatMap,List.map_map,Function.comp_def]

theorem indexedOccurrences_append {α : Type*} (φ ψ : List (List α)) :
    indexedOccurrences (φ++ψ) = indexedOccurrences φ ++
      (indexedOccurrences ψ).map (fun o=>(φ.length+o.1,o.2)) := by
  induction φ with
  | nil => simp [indexedOccurrences]
  | cons c φ ih =>
    simp only [List.cons_append,indexedOccurrences_cons,ih,List.map_append,
      List.map_map,List.length_cons]
    simp [List.append_assoc,Function.comp_def,Nat.add_assoc,Nat.add_comm]

theorem indexedOccurrences_flatMap {α β : Type*} (f : β → List (List α))
    (r : Nat) (hf : ∀b,(f b).length=r) (xs : List β) :
    indexedOccurrences (xs.flatMap f) =
      (indexedOccurrences (xs.map (fun b=>indexedOccurrences (f b)))).map
        (fun x=>(r*x.1+x.2.1,x.2.2)) := by
  induction xs with
  | nil => simp [indexedOccurrences]
  | cons b xs ih =>
    simp only [List.flatMap_cons,indexedOccurrences_append,hf,List.map_cons,
      indexedOccurrences_cons,List.map_append,List.map_map,ih]
    simp [Function.comp_def,Nat.mul_add,Nat.add_comm,Nat.add_left_comm]

/-- This is the actual executable compiler's full occurrence list, including
the global clause numbers, not an unnumbered multiset of incidences. -/
theorem compile_occurrences (φ : CNF Nat) :
    EncodedCNFIndependent.occurrences (ExactOneToOrdinarySAT.compile φ) =
      (indexedOccurrences (φ.map (fun c=>EncodedCNFIndependent.occurrences
        (ExactOneToOrdinarySAT.clause c)))).map
          (fun x=>(4*x.1+x.2.1,x.2.2)) :=
  indexedOccurrences_flatMap ExactOneToOrdinarySAT.clause 4 (fun _=>rfl) φ

theorem clause_occurrence_length (c : Clause Nat) (hc : c.length=3) :
    (EncodedCNFIndependent.occurrences (ExactOneToOrdinarySAT.clause c)).length=9 := by
  obtain ⟨a,b,d,rfl⟩ := List.length_eq_three.mp hc
  rfl

theorem compile_occurrence_length (φ : CNF Nat) (hφ : ∀c∈φ,c.length=3) :
    (EncodedCNFIndependent.occurrences (ExactOneToOrdinarySAT.compile φ)).length=
      9*φ.length := by
  change (indexedOccurrences (φ.flatMap ExactOneToOrdinarySAT.clause)).length=_
  induction φ with
  | nil => rfl
  | cons c φ ih =>
    have hc := clause_occurrence_length c (hφ c (by simp))
    have ht := ih (fun d hd=>hφ d (by simp [hd]))
    rw [List.flatMap_cons,indexedOccurrences_append,List.length_append,List.length_map]
    change (EncodedCNFIndependent.occurrences (ExactOneToOrdinarySAT.clause c)).length+
      (indexedOccurrences (φ.flatMap ExactOneToOrdinarySAT.clause)).length=_
    rw [hc,ht,List.length_cons]
    omega

theorem indexedOccurrences_ofFn {α : Type*} {n : Nat} (f : Fin n → List α) :
    indexedOccurrences (List.ofFn f) =
      (List.ofFn (fun i => (f i).map (fun a=>(i.val,a)))).flatten := by
  induction n with
  | zero => simp [indexedOccurrences]
  | succ n ih =>
    rw [List.ofFn_succ,indexedOccurrences_cons,ih]
    conv_rhs => rw [List.ofFn_succ]
    simp [List.map_flatten,List.map_ofFn,List.map_map,Function.comp_def]

theorem flatten_ofFn_lookup {α : Type*} {n r : Nat} (f : Fin n → Fin r → α)
    (i : Fin n) (j : Fin r) (d : α) :
    ((List.ofFn (fun i=>List.ofFn (f i))).flatten).getD (i.val*r+j.val) d = f i j := by
  have he : (List.ofFn (fun i=>List.ofFn (f i))).flatten =
      List.ofFn (fun k : Fin (n*r)=> f (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) := by
    rw [List.ofFn_mul]
    congr 1
    apply congrArg List.ofFn
    funext i
    apply congrArg List.ofFn
    funext j
    have hk : (⟨i.val*r+j.val,by nlinarith [i.isLt,j.isLt]⟩ : Fin (n*r)) =
        finProdFinEquiv (i,j) := by
      apply Fin.ext
      simp [finProdFinEquiv,Nat.mul_comm,Nat.add_comm]
    rw [hk,Equiv.symm_apply_apply]
  rw [he]
  have hi : i.val*r+j.val = (finProdFinEquiv (i,j)).val := by
    simp [finProdFinEquiv,Nat.mul_comm,Nat.add_comm]
  rw [hi]
  simp only [List.getD,List.getElem?_ofFn,dite_eq_left (finProdFinEquiv (i,j)).isLt,
    Option.getD_some,Fin.eta,Equiv.symm_apply_apply]

#print axioms compile_occurrences
#print axioms clause_occurrence_length
#print axioms compile_occurrence_length
end SourceCountingReduction.ClauseRibbon
