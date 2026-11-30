import GluonHardness.EncodedClauseRibbon

noncomputable section
namespace SourceCountingReduction.EncodedClauseRibbon
open ClauseRibbon

def rawIndex (n : Nat) : ((Fin n × Fin 3) × Fin 3) ≃ Fin (n*9) :=
  ((Equiv.prodAssoc (Fin n) (Fin 3) (Fin 3)).trans
    (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv)).trans finProdFinEquiv

theorem rawIndex_val {n : Nat} (d : (Fin n × Fin 3) × Fin 3) :
    (rawIndex n d).val=9*d.1.1.val+3*d.1.2.val+d.2.val := by
  simp [rawIndex,finProdFinEquiv,Nat.mul_comm,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]

theorem localEncoding_ofFn (b : Bool) : localEncoding b=
    List.ofFn (fun i : Fin 9=>(clauseEdgeEnumeration b (finProdFinEquiv.symm i)).val) := by
  cases b <;> decide +kernel

theorem map_range_ofFn {α : Type*} (f : Nat → α) (n : Nat) :
    (List.range n).map f=List.ofFn (fun i : Fin n=>f i.val) := by
  apply List.ext_getElem
  · simp
  · intro i hi hj; simp

theorem encoding_flatten (reversed : List Bool) : encoding reversed=
    (List.ofFn (fun c : Fin reversed.length=>List.ofFn (fun k : Fin 9=>
      9*c.val+(clauseEdgeEnumeration (reversed.getD c.val false) (finProdFinEquiv.symm k)).val))).flatten := by
  rw [encoding,List.flatMap_def,map_range_ofFn]
  congr 1
  apply congrArg List.ofFn
  funext c
  rw [localEncoding_ofFn,List.map_ofFn]
  rfl

theorem encoding_length (reversed : List Bool) : (encoding reversed).length=reversed.length*9 := by
  rw [encoding_flatten]
  simp only [List.length_flatten,List.map_ofFn,Function.comp_def,List.length_ofFn,
    List.ofFn_const,List.sum_replicate,Nat.nsmul_eq_mul]

theorem encoding_lookup (reversed : List Bool) (d : (Fin reversed.length × Fin 3) × Fin 3) :
    (encoding reversed).getD (rawIndex reversed.length d).val 0=
      (expandedOccurrenceEnumeration (fun c=>reversed.getD c.val false) d).val := by
  rcases d with ⟨⟨c,p⟩,j⟩
  rw [encoding_flatten,rawIndex_val]
  have he : 9*c.val+3*p.val+j.val=c.val*9+(finProdFinEquiv (p,j)).val := by
    simp [finProdFinEquiv,Nat.mul_comm,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]
  rw [he,flatten_ofFn_lookup,Equiv.symm_apply_apply]
  simp [expandedOccurrenceEnumeration,finProdFinEquiv,Nat.mul_comm,Nat.add_comm]

theorem encoding_ofFn (reversed : List Bool) : encoding reversed=
    List.ofFn (fun i : Fin (reversed.length*9)=>
      (expandedOccurrenceEnumeration (fun c=>reversed.getD c.val false) ((rawIndex reversed.length).symm i)).val) := by
  apply List.ext_getElem
  · rw [encoding_length,List.length_ofFn]
  · intro i hi hj
    have hib : i<reversed.length*9 := by simpa only [encoding_length] using hi
    obtain ⟨d,hd⟩ := (rawIndex reversed.length).surjective ⟨i,hib⟩
    have hh := encoding_lookup reversed d
    have hid : (rawIndex reversed.length d).val=i := congrArg Fin.val hd
    rw [hid,List.getD_eq_getElem _ _ hi] at hh
    simp only [List.getElem_ofFn]
    rw [hh,←hd,Equiv.symm_apply_apply]

theorem encoding_nodup (reversed : List Bool) : (encoding reversed).Nodup := by
  rw [encoding_ofFn]
  exact List.nodup_ofFn.mpr (Fin.val_injective.comp
    ((expandedOccurrenceEnumeration _).injective.comp (rawIndex reversed.length).symm.injective))

theorem encoding_index (reversed : List Bool) (d : (Fin reversed.length × Fin 3) × Fin 3) :
    (encoding reversed).idxOf (expandedOccurrenceEnumeration (fun c=>reversed.getD c.val false) d).val=
      (rawIndex reversed.length d).val := by
  have hi : (rawIndex reversed.length d).val<(encoding reversed).length := by
    rw [encoding_length]; exact (rawIndex reversed.length d).isLt
  have hh := encoding_lookup reversed d
  rw [List.getD_eq_getElem _ _ hi] at hh
  rw [←hh]
  exact (encoding_nodup reversed).idxOf_getElem _ hi

#print axioms encoding_lookup
#print axioms encoding_index
end SourceCountingReduction.EncodedClauseRibbon
