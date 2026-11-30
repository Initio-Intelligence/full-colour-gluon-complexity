import GluonHardness.EncodedSeedSchedule
import GluonHardness.SeedSelectedSchedule
import GluonHardness.EncodedParentHierarchy

/-! The finite arrays implement the already verified actual retained parent schedule. -/
namespace EncodedSeedScheduleCorrect
open EncodedSeedSchedule Color.SeedSelectedSchedule Color.SameParentWord
open Color.AngularCurrentLimit Color.RetainedWordTrace EncodedParentHierarchy

def encodeWord {r : ℕ} (w : List (Fin r × Fin r)) : List (ℕ × ℕ) :=
  w.map (fun ij => (ij.1.val,ij.2.val))

theorem passWord_ofFn {r n : ℕ} (sites : Fin n → Fin r) :
    passWord sites=(List.ofFn (fun i => (sites i,sites i))).reverse := by
  induction n with
  | zero => simp [passWord]
  | succ n ih => simp [passWord,List.ofFn_succ,ih]

theorem encode_pass (r : ℕ) : encodeWord (passWord (id : Fin r → Fin r))=passPairs r := by
  rw [passWord_ofFn]
  simp only [encodeWord,List.map_reverse,List.map_ofFn,Function.comp_def,id_eq,passPairs]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    simp

theorem encode_mixing (r k : ℕ) : encodeWord (mixingWord r k)=mixingPairs r k := by
  induction k with
  | zero => simp [mixingWord,mixingPairs,encodeWord]
  | succ k ih =>
    rw [mixingWord,mixingPairs_succ]
    simp only [encodeWord,List.map_append]
    change encodeWord (mixingWord r k)++encodeWord (passWord (id : Fin r → Fin r))=_
    rw [ih,encode_pass]

theorem schedule_pairs (g k : ℕ) (w : List (Fin (4+g) × Fin (4+g))) :
    schedulePairs g k (encodeWord w)=
      List.replicate g (0,0)++encodeWord (mixingWord (4+g) k++w) := by
  simp only [schedulePairs,encodeWord,List.map_append]
  rw [show List.map (fun ij : Fin (4+g) × Fin (4+g) => (ij.1.val,ij.2.val))
    (mixingWord (4+g) k)=mixingPairs (4+g) k from encode_mixing _ _]
  exact List.append_assoc _ _ _

theorem growth_index_pair (g : ℕ) (w : List (Fin (4+g) × Fin (4+g))) (n : ℕ) :
    ((selectedIndex (growthParent g (fun j => (wordParent w ⟨0,by omega⟩ j).1)) n).val,
     (selectedIndex (growthParent g (fun j => (wordParent w ⟨0,by omega⟩ j).2)) n).val)=
      (List.replicate g (0,0)++encodeWord w)[n]?.getD (0,0) := by
  by_cases hn : n<g
  · simp [selectedIndex,growthParent,hn,List.getElem?_append,encodeWord]
  · simp only [selectedIndex,growthParent,hn,Equiv.apply_symm_apply,
      List.getElem?_append,List.length_replicate,encodeWord,List.getElem?_map,wordParent]
    simp only [dite_false,ite_false]
    cases w[n-g]? <;> simp

theorem schedule_index_pair (g k : ℕ) (w : List (Fin (4+g) × Fin (4+g))) (n : ℕ) :
    ((selectedIndex (scheduleParent g k w false) n).val,
     (selectedIndex (scheduleParent g k w true) n).val)=
      (schedulePairs g k (encodeWord w))[n]?.getD (0,0) := by
  have h := growth_index_pair g (mixingWord (4+g) k++w) n
  rw [← schedule_pairs] at h
  exact h

theorem parentZ_correct (g k : ℕ) (w : List (Fin (4+g) × Fin (4+g))) :
    parentZ g k (encodeWord w)=parentList (scheduleParent g k w false) (scheduleLength g k w) := by
  apply List.ext_getElem
  · simp [parentZ,parentList,schedulePairs_length,scheduleLength,encodeWord]
  · intro i hi hi'
    have h := congrArg Prod.fst (schedule_index_pair g k w i)
    have hh : i<(schedulePairs g k (encodeWord w)).length := by simpa [parentZ] using hi
    rw [List.getElem?_eq_getElem hh] at h
    simpa [parentZ,parentList,selectedIndex] using h.symm

theorem parentW_correct (g k : ℕ) (w : List (Fin (4+g) × Fin (4+g))) :
    parentW g k (encodeWord w)=parentList (scheduleParent g k w true) (scheduleLength g k w) := by
  apply List.ext_getElem
  · simp [parentW,parentList,schedulePairs_length,scheduleLength,encodeWord]
  · intro i hi hi'
    have h := congrArg Prod.snd (schedule_index_pair g k w i)
    have hh : i<(schedulePairs g k (encodeWord w)).length := by simpa [parentW] using hi
    rw [List.getElem?_eq_getElem hh] at h
    simpa [parentW,parentList,selectedIndex] using h.symm

def decodeParent (parents : List ℕ) : ∀ n,Fin 4 ⊕ Fin n := fun n =>
  finSumFinEquiv.symm ⟨min (parents[n]?.getD 0) (3+n), by have := Nat.min_le_right (parents[n]?.getD 0) (3+n); omega⟩

theorem parentZ_get (g k : ℕ) (w : List (Fin (4+g) × Fin (4+g))) (n : ℕ) :
    (parentZ g k (encodeWord w))[n]?.getD 0=(selectedIndex (scheduleParent g k w false) n).val := by
  have h := congrArg Prod.fst (schedule_index_pair g k w n)
  dsimp only at h
  simp only [parentZ,List.getElem?_map]
  rw [h]
  cases (schedulePairs g k (encodeWord w))[n]? <;> rfl

theorem parentW_get (g k : ℕ) (w : List (Fin (4+g) × Fin (4+g))) (n : ℕ) :
    (parentW g k (encodeWord w))[n]?.getD 0=(selectedIndex (scheduleParent g k w true) n).val := by
  have h := congrArg Prod.snd (schedule_index_pair g k w n)
  dsimp only at h
  simp only [parentW,List.getElem?_map]
  rw [h]
  cases (schedulePairs g k (encodeWord w))[n]? <;> rfl

theorem parents_valid (g k : ℕ) (w : List (Fin (4+g) × Fin (4+g))) (n : ℕ) :
    (parentZ g k (encodeWord w))[n]?.getD 0<4+n ∧
      (parentW g k (encodeWord w))[n]?.getD 0<4+n := by
  rw [parentZ_get,parentW_get]
  exact ⟨(selectedIndex _ _).isLt,(selectedIndex _ _).isLt⟩

theorem decode_parentZ (g k : ℕ) (w : List (Fin (4+g) × Fin (4+g))) :
    decodeParent (parentZ g k (encodeWord w))=scheduleParent g k w false := by
  funext n
  apply finSumFinEquiv.injective
  apply Fin.ext
  simp only [decodeParent,Equiv.apply_symm_apply]
  rw [parentZ_get]
  exact Nat.min_eq_left (by have := (selectedIndex (scheduleParent g k w false) n).isLt; omega)

theorem decode_parentW (g k : ℕ) (w : List (Fin (4+g) × Fin (4+g))) :
    decodeParent (parentW g k (encodeWord w))=scheduleParent g k w true := by
  funext n
  apply finSumFinEquiv.injective
  apply Fin.ext
  simp only [decodeParent,Equiv.apply_symm_apply]
  rw [parentW_get]
  exact Nat.min_eq_left (by have := (selectedIndex (scheduleParent g k w true) n).isLt; omega)

theorem compiled_schedule_trace (g k : ℕ) (w : List (Fin (4+g) × Fin (4+g))) :
    Matrix.trace (selectedEvolution (decodeParent (parentZ g k (encodeWord w)))
      (decodeParent (parentW g k (encodeWord w))) Color.FourGluonSeed.seed (scheduleLength g k w)) =
      (6 : ℂ)^(g+(4+g)*k) * Matrix.trace
        ((Color.LocalChannelPass.localPass (4+g))^[k] (Color.FourGluonSeed.grownSeed g) *
          Color.DipoleWordBounds.wordObservable w) := by
  rw [decode_parentZ,decode_parentW]
  exact schedule_trace g k w

#print axioms parents_valid
#print axioms compiled_schedule_trace
#print axioms parentZ_correct
#print axioms parentW_correct
#print axioms encode_pass
#print axioms encode_mixing
end EncodedSeedScheduleCorrect
