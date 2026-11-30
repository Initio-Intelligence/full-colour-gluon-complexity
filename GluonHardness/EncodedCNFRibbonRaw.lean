import GluonHardness.EncodedCNFRibbon

noncomputable section
namespace SourceCountingReduction.EncodedCNFRibbon
open Color.MedialNetwork EncodedCNFIndependent CNFOrderedRibbon VariableSubdivision SubdivisionInterpolation

variable {n : Nat}

theorem table_eq_ofFn (σ : Equiv.Perm (Fin n)) (table : List Nat)
    (hlen : table.length=n) (ht : ∀i : Fin n,table.getD i.val 0=(σ i).val) :
    table=List.ofFn (fun i=>(σ i).val) := by
  apply List.ext_getElem
  · simpa using hlen
  · intro i hi hj
    have hi' : i<n := by omega
    have hh := ht ⟨i,hi'⟩
    simpa only [List.getD_eq_getElem _ _ hi,List.getElem_ofFn] using hh

theorem table_nodup (σ : Equiv.Perm (Fin n)) (table : List Nat)
    (hlen : table.length=n) (ht : ∀i : Fin n,table.getD i.val 0=(σ i).val) : table.Nodup := by
  rw [table_eq_ofFn σ table hlen ht]
  exact List.nodup_ofFn.mpr (Fin.val_injective.comp σ.injective)

theorem inverse_lookup (σ : Equiv.Perm (Fin n)) (table : List Nat)
    (hlen : table.length=n) (ht : ∀i : Fin n,table.getD i.val 0=(σ i).val) (i : Fin n) :
    table.idxOf i.val=(σ.symm i).val := by
  have hi : (σ.symm i).val<table.length := by rw [hlen]; exact (σ.symm i).isLt
  have hh := ht (σ.symm i)
  rw [Equiv.apply_symm_apply,List.getD_eq_getElem _ _ hi] at hh
  rw [←hh]
  exact (table_nodup σ table hlen ht).idxOf_getElem _ hi

def standardIndex (O : Nat) : Dart (O*4) ≃ Fin (O*8) :=
  finProdFinEquiv.trans (finCongr (by omega))

theorem standardIndex_val {O : Nat} (d : Dart (O*4)) :
    (standardIndex O d).val=2*d.1.val+d.2.val := by
  simp [standardIndex,finProdFinEquiv,Nat.mul_comm,Nat.add_comm]

theorem standardIndex_enumeration {O : Nat} (d : Darts O) :
    standardIndex O (dartEnumeration O d)=finProdFinEquiv d := by
  rcases d with ⟨o,k⟩
  obtain ⟨⟨j,s⟩,rfl⟩ := (finProdFinEquiv : Fin 4 × Fin 2 ≃ Fin 8).surjective k
  rw [dartEnumeration_pair]
  apply Fin.ext
  simp [standardIndex,finProdFinEquiv,Nat.mul_comm,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc,Nat.mul_add]
  ring

def rawPermutation {O : Nat} (ν θ : Equiv.Perm (Fin O)) (sign : Fin O → Bool) : Equiv.Perm (Fin (O*8)) :=
  ((standardIndex O).symm.trans (standardRotation ν θ sign)).trans (standardIndex O)

theorem rawPermutation_step {O : Nat} (ν θ : Equiv.Perm (Fin O)) (sign : Fin O → Bool) (d : Darts O) :
    rawPermutation ν θ sign (finProdFinEquiv d)=finProdFinEquiv (rotation ν θ sign d) := by
  rw [←standardIndex_enumeration d]
  simp only [rawPermutation,Equiv.trans_apply,Equiv.symm_apply_apply]
  rw [←dartEnumeration_rotation,standardIndex_enumeration]

theorem rawRotate_eq (os : List Occurrence) (next clauses : List Nat)
    (ν θ : Equiv.Perm (Fin os.length))
    (hn : next.length=os.length) (hc : clauses.length=os.length)
    (ht : ∀i : Fin os.length,next.getD i.val 0=(ν i).val)
    (hu : ∀i : Fin os.length,clauses.getD i.val 0=(θ i).val)
    (d : Darts os.length) :
    rawRotate os next clauses (finProdFinEquiv d).val=
      (finProdFinEquiv (rotation ν θ (fun o=>(os.get o).2.2) d)).val := by
  rcases d with ⟨o,j⟩
  have hd : (finProdFinEquiv (o,j)).val/8=o.val := by
    simp only [finProdFinEquiv,Equiv.coe_fn_mk]; omega
  have hm : (finProdFinEquiv (o,j)).val%8=j.val := by
    simp only [finProdFinEquiv,Equiv.coe_fn_mk]; omega
  rw [rawRotate,hd,hm,inverse_lookup ν next hn ht o,inverse_lookup θ clauses hc hu o,ht,hu]
  have hs : (os.getD o.val (0,(0,false))).2.2=(os.get o).2.2 := by
    rw [List.getD_eq_getElem _ _ o.isLt,List.get_eq_getElem]
  have hs' : (os.getD (ν o).val (0,(0,false))).2.2=(os.get (ν o)).2.2 := by
    rw [List.getD_eq_getElem _ _ (ν o).isLt,List.get_eq_getElem]
  rw [hs,hs']
  fin_cases j <;>
    simp [rotation,rotate,finProdFinEquiv,Nat.mul_comm,Nat.add_comm] <;> split_ifs <;> rfl

theorem rawTable_length (os : List Occurrence) (next clauses : List Nat) :
    (rawTable os next clauses).length=os.length*8 := by simp [rawTable]

theorem rawTable_lookup (os : List Occurrence) (next clauses : List Nat)
    (ν θ : Equiv.Perm (Fin os.length))
    (hn : next.length=os.length) (hc : clauses.length=os.length)
    (ht : ∀i : Fin os.length,next.getD i.val 0=(ν i).val)
    (hu : ∀i : Fin os.length,clauses.getD i.val 0=(θ i).val)
    (i : Fin (os.length*8)) :
    (rawTable os next clauses).getD i.val 0=
      (rawPermutation ν θ (fun o=>(os.get o).2.2) i).val := by
  obtain ⟨d,rfl⟩ := (finProdFinEquiv : Darts os.length ≃ Fin (os.length*8)).surjective i
  rw [rawPermutation_step,List.getD_eq_getElem _ _ (by rw [rawTable_length]; exact (finProdFinEquiv d).isLt)]
  simp only [rawTable,List.getElem_map,List.getElem_range]
  exact rawRotate_eq os next clauses ν θ hn hc ht hu d

#print axioms rawRotate_eq
#print axioms rawTable_lookup
end SourceCountingReduction.EncodedCNFRibbon
