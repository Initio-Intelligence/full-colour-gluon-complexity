import GluonHardness.EncodedSubdivisionEnumeration

/-! The executable rotation entries are the actual subdivision rotation. -/
namespace EncodedSubdivisionEnumeration
open VariableSubdivision Color.MedialNetwork

def dartValue {e : Nat} (d : Dart e) : Nat := 2*d.1.val+d.2.val

theorem dartValue_eq {e : Nat} (d : Dart e) : dartValue d=(finProdFinEquiv d).val := by
  change 2*d.1.val+d.2.val=d.2.val+2*d.1.val
  omega

def sourceTable {e : Nat} (σ : Equiv.Perm (Dart e)) : List Nat :=
  List.ofFn (fun i : Fin (e*2) => dartValue (σ (finProdFinEquiv.symm i)))

theorem sourceTable_get {e : Nat} (σ : Equiv.Perm (Dart e)) (d : Dart e) :
    (sourceTable σ)[dartValue d]?.getD 0=dartValue (σ d) := by
  rw [dartValue_eq d]
  simp only [sourceTable,List.getElem?_ofFn,Fin.isLt,dif_pos,Fin.eta,Option.getD_some,Equiv.symm_apply_apply]

def rawValue {e : Nat} (n : Fin e → Nat) (d : RawDart n) : Nat :=
  2*(edgeEquiv n d.1).val+d.2.val

theorem segmentIndex_correct {e : Nat} (n : Fin e → Nat) (i : Fin e) (j : Fin (n i+1)) :
    EncodedSubdivision.segmentIndex (List.ofFn n) i.val j.val=(edgeEquiv n ⟨i,j⟩).val := by
  unfold EncodedSubdivision.segmentIndex
  rw [lengths_ofFn]
  exact index_correct (fun i => n i+1) ⟨i,j⟩

theorem embedOld_correct {e : Nat} (n : Fin e → Nat) (d : Dart e) :
    EncodedSubdivision.embedOld (List.ofFn n) (dartValue d)=rawValue n (oldDart n d) := by
  have hd : dartValue d/2=d.1.val := by unfold dartValue; have := d.2.isLt; omega
  have hm : dartValue d%2=d.2.val := by unfold dartValue; have := d.2.isLt; omega
  unfold EncodedSubdivision.embedOld
  rw [hd,hm]
  rcases d with ⟨i,s⟩
  fin_cases s
  · simp only [ite_true]
    have hi := segmentIndex_correct n i 0
    simp only [Fin.val_zero] at hi
    rw [hi]
    rfl
  · simp only [Nat.one_ne_zero,ite_false,sizeAt]
    have hi := segmentIndex_correct n i (Fin.last (n i))
    simp only [Fin.val_last] at hi
    rw [hi]
    rfl

theorem rotationZero_correct {e : Nat} (σ : Equiv.Perm (Dart e)) (n : Fin e → Nat)
    (i : Fin e) (j : Fin (n i+1)) :
    EncodedSubdivision.rotationZero (List.ofFn n) (sourceTable σ) i.val j.val=
      rawValue n (rawRotation σ n (segment n i j 0)) := by
  refine Fin.cases ?_ (fun j => ?_) j
  · change EncodedSubdivision.rotationZero (List.ofFn n) (sourceTable σ) i.val 0=
      rawValue n (rawRotation σ n (oldDart n (i,0)))
    rw [rotation_old]
    unfold EncodedSubdivision.rotationZero
    simp only [ite_true]
    change EncodedSubdivision.embedOld (List.ofFn n) ((sourceTable σ)[dartValue (i,0)]?.getD 0)=_
    rw [sourceTable_get,embedOld_correct]
  · change EncodedSubdivision.rotationZero (List.ofFn n) (sourceTable σ) i.val (j.val+1)=
      rawValue n (rawRotation σ n (newDart n (⟨i,j⟩,0)))
    rw [rotation_new]
    unfold EncodedSubdivision.rotationZero
    simp only [Nat.add_eq_zero_iff,Nat.one_ne_zero,and_false,ite_false,Nat.add_sub_cancel]
    have hi := segmentIndex_correct n i j.castSucc
    simp only [Fin.coe_castSucc] at hi
    rw [hi]
    rfl

theorem rotationOne_correct {e : Nat} (σ : Equiv.Perm (Dart e)) (n : Fin e → Nat)
    (i : Fin e) (j : Fin (n i+1)) :
    EncodedSubdivision.rotationOne (List.ofFn n) (sourceTable σ) i.val j.val=
      rawValue n (rawRotation σ n (segment n i j 1)) := by
  refine Fin.lastCases ?_ (fun j => ?_) j
  · change EncodedSubdivision.rotationOne (List.ofFn n) (sourceTable σ) i.val (n i)=
      rawValue n (rawRotation σ n (oldDart n (i,1)))
    rw [rotation_old]
    unfold EncodedSubdivision.rotationOne
    rw [sizeAt,if_pos rfl]
    change EncodedSubdivision.embedOld (List.ofFn n) ((sourceTable σ)[dartValue (i,1)]?.getD 0)=_
    rw [sourceTable_get,embedOld_correct]
  · change EncodedSubdivision.rotationOne (List.ofFn n) (sourceTable σ) i.val j.val=
      rawValue n (rawRotation σ n (newDart n (⟨i,j⟩,1)))
    rw [rotation_new]
    unfold EncodedSubdivision.rotationOne
    rw [sizeAt,if_neg (ne_of_lt j.isLt)]
    have hi := segmentIndex_correct n i j.succ
    simp only [Fin.val_succ] at hi
    rw [hi]
    rfl

theorem rotationTable_correct {e : Nat} (σ : Equiv.Perm (Dart e)) (n : Fin e → Nat) :
    EncodedSubdivision.rotationTable (List.ofFn n) (sourceTable σ)=
      (List.ofFn (fun i : Fin (∑ t : Fin e,(n t+1)) =>
        [rawValue n (rawRotation σ n ((edgeEquiv n).symm i,0)),
         rawValue n (rawRotation σ n ((edgeEquiv n).symm i,1))])).flatten := by
  unfold EncodedSubdivision.rotationTable
  rw [lengths_ofFn,blocks_ordered,List.flatMap, List.map_ofFn]
  congr 1
  apply congrArg List.ofFn
  funext i
  let d := (edgeEquiv n).symm i
  change [EncodedSubdivision.rotationZero (List.ofFn n) (sourceTable σ) d.1.val d.2.val,
    EncodedSubdivision.rotationOne (List.ofFn n) (sourceTable σ) d.1.val d.2.val]=_
  rw [rotationZero_correct,rotationOne_correct]
  rfl

#print axioms sourceTable_get
#print axioms rotationTable_correct
end EncodedSubdivisionEnumeration
