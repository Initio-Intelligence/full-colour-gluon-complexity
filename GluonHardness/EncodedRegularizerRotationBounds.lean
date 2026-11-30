import GluonHardness.EncodedRegularizerRotation
import GluonHardness.CubicRegularizerRibbonIteration

namespace SourceCountingReduction.EncodedRegularizerRotation
open EncodedCNFIndependent EncodedISRegularizer

theorem graphPrefix_length (N : Nat) (es : List Edge) (k : Nat) :
    (graphPrefix N es k).length=es.length+8*k := by
  induction k with
  | zero => simp [graphPrefix]
  | succ k ih =>
    simp only [graphPrefix,List.range_succ,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,List.length_append,CubicRegularizerRibbon.gadget_length] at *
    omega

theorem representative_le (es : List Edge) (v : Nat) :
    EncodedCubicIncidence.representative es v≤es.length*2 := by
  have h := List.idxOf_le_length (l:=EncodedCubicIncidence.labels es) (a:=v)
  simpa [EncodedCubicIncidence.representative,EncodedCubicIncidence.labels] using h

theorem tileNext_bound (i : Nat) : tileNext.getD i 0≤15 := by
  by_cases hi : i<16
  · interval_cases i <;> decide
  · have hh : tileNext.length ≤ i := by simp only [tileNext,List.length_cons,List.length_nil]; omega
    rw [List.getD_eq_default tileNext 0 hh]
    omega

theorem attachNext_bound (m a B : Nat) (table : List Nat)
    (ha : a≤m*2) (hm : (m+8)*2≤B) (ht : ∀t∈table,t≤B) (d : Nat) :
    attachNext m a table d≤B := by
  have hh : table.getD d 0≤B := by
    by_cases hd : d<table.length
    · rw [List.getD_eq_getElem _ _ hd]
      exact ht _ (List.getElem_mem hd)
    · rw [List.getD_eq_default table 0 (by omega)]; omega
  unfold attachNext
  dsimp only
  split_ifs
  · omega
  · exact hh
  · omega
  · have := tileNext_bound (d-m*2); omega

theorem attachTable_length (m a : Nat) (table : List Nat) :
    (attachTable m a table).length=(m+8)*2 := by simp [attachTable]

theorem state_index (x : Input) (k : Nat) : (state x k).1=k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change ((step x)^[k+1] (0,x.2.2)).1=k+1
    rw [Function.iterate_succ_apply']
    change (state x k).1+1=k+1
    rw [ih]

theorem state_length_bound (x : Input) (k : Nat) :
    (state x k).2.length≤x.2.2.length+(x.2.1.length+8*k+8)*2 := by
  cases k with
  | zero => simp [state]
  | succ k =>
    change ((step x)^[k+1] (0,x.2.2)).2.length≤_
    rw [Function.iterate_succ_apply']
    change (attachTable (graphPrefix x.1 x.2.1 (state x k).1).length _ _).length≤_
    rw [attachTable_length,graphPrefix_length,state_index]
    omega

theorem state_entries_bound (x : Input) (k : Nat) :
    ∀t∈(state x k).2,t≤x.2.2.sum+(x.2.1.length+8*k+8)*2 := by
  induction k with
  | zero =>
    intro t ht
    have hh := List.single_le_sum (fun a _ => Nat.zero_le a) t ht
    change t≤x.2.2.sum+_
    exact hh.trans (Nat.le_add_right _ _)
  | succ k ih =>
    intro t ht
    change t∈((step x)^[k+1] (0,x.2.2)).2 at ht
    rw [Function.iterate_succ_apply'] at ht
    change t∈attachTable (graphPrefix x.1 x.2.1 (state x k).1).length
      (EncodedCubicIncidence.representative _ _) (state x k).2 at ht
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp ht
    apply attachNext_bound
    · exact representative_le _ _
    · rw [graphPrefix_length,state_index]; omega
    · intro u hu
      have := ih u hu
      omega
end SourceCountingReduction.EncodedRegularizerRotation
