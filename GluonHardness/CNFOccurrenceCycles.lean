import GluonHardness.CNFIndependentKernel
import GluonHardness.EncodedCNFIndependent
import Mathlib.GroupTheory.Perm.List

/-! Actual occurrence permutations, with one cycle per occurring variable. -/
noncomputable section
namespace SourceCountingReduction.CNFOccurrenceCycles
open EncodedCNFIndependent

def varOf (os : List Occurrence) (o : Fin os.length) : Nat := (os.get o).2.1
def block (os : List Occurrence) (v : Nat) : List (Fin os.length) :=
  (List.finRange os.length).filter (fun o => decide (varOf os o=v))

theorem mem_block (os : List Occurrence) (v : Nat) (o : Fin os.length) :
    o∈block os v ↔ varOf os o=v := by simp [block]
theorem block_nodup (os : List Occurrence) (v : Nat) : (block os v).Nodup :=
  (List.nodup_finRange _).filter _

def next (os : List Occurrence) (o : Fin os.length) : Fin os.length :=
  (block os (varOf os o)).formPerm o

theorem var_next (os : List Occurrence) (o : Fin os.length) : varOf os (next os o)=varOf os o := by
  apply (mem_block _ _ _).mp
  exact List.formPerm_apply_mem_of_mem ((mem_block _ _ _).mpr rfl)

theorem next_injective (os : List Occurrence) : Function.Injective (next os) := by
  intro o p h
  have hv : varOf os o=varOf os p := by rw [←var_next os o,←var_next os p,h]
  unfold next at h
  rw [hv] at h
  exact (block os (varOf os p)).formPerm.injective h

def nextEquiv (os : List Occurrence) : Equiv.Perm (Fin os.length) :=
  Equiv.ofBijective (next os) ((Finite.injective_iff_bijective).mp (next_injective os))

theorem list_sameCycle {α : Type} [Fintype α] [DecidableEq α] (l : List α) (hl : l.Nodup)
    (o p : α) (ho : o∈l) (hp : p∈l) : l.formPerm.SameCycle o p := by
  cases l with
  | nil => simp at ho
  | cons a l =>
    have reach (x : α) (hx : x∈a::l) : (a::l).formPerm.SameCycle a x := by
      obtain ⟨i,hi⟩ := List.mem_iff_get.mp hx
      have hh := List.formPerm_pow_apply_head a l hl i.val
      have he : ((a::l).formPerm^i.val) a=x := by
        rw [hh]
        simpa only [Nat.mod_eq_of_lt i.isLt,List.get_eq_getElem] using hi
      have hs' : (a::l).formPerm.SameCycle a (((a::l).formPerm^i.val) a) :=
        (Equiv.Perm.SameCycle.refl (a::l).formPerm a).pow_right
      simpa only [he] using hs'
    exact (reach o ho).symm.trans (reach p hp)

theorem next_power_block (os : List Occurrence) (v : Nat) (o : Fin os.length)
    (ho : o∈block os v) (k : Nat) :
    ((nextEquiv os)^k) o=((block os v).formPerm^k) o := by
  induction k generalizing o with
  | zero => rfl
  | succ k ih =>
    have hv := (mem_block _ _ _).mp ho
    have hn : nextEquiv os o=(block os v).formPerm o := by
      change next os o=_
      simp only [next,hv]
    rw [pow_succ,Equiv.Perm.mul_apply,hn,ih _ (List.formPerm_apply_mem_of_mem ho),
      pow_succ,Equiv.Perm.mul_apply]

theorem same_variable_cycle (os : List Occurrence) (o p : Fin os.length)
    (h : varOf os o=varOf os p) : (nextEquiv os).SameCycle o p := by
  have ho := (mem_block os (varOf os p) o).mpr h
  have hp := (mem_block os (varOf os p) p).mpr rfl
  obtain ⟨k,hk⟩ := (list_sameCycle _ (block_nodup _ _) o p ho hp).exists_nat_pow_eq
  have he : ((nextEquiv os)^k) o=p := by rw [next_power_block os _ o ho,hk]
  have hs : (nextEquiv os).SameCycle o (((nextEquiv os)^k) o) :=
    (Equiv.Perm.SameCycle.refl _ _).pow_right
  simpa only [he] using hs

theorem finRange_values (n : Nat) : (List.finRange n).map Fin.val=List.range n := by
  apply List.ext_getElem
  · simp
  · intro i hi hj; simp

theorem block_values (os : List Occurrence) (v : Nat) :
    (block os v).map Fin.val=EncodedCNFIndependent.block os v := by
  unfold block EncodedCNFIndependent.block
  rw [←finRange_values,List.filter_map]
  congr 1
  apply List.filter_congr
  intro o ho
  simp only [Function.comp_apply,varOf,List.getD_eq_getElem _ _ o.isLt,List.get_eq_getElem]
  congr 1

theorem idxOf_map_val {n : Nat} (l : List (Fin n)) (o : Fin n) :
    (l.map Fin.val).idxOf o.val=l.idxOf o := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : a=o
    · subst a; simp
    · have hv : a.val≠o.val := fun hh => h (Fin.ext hh)
      simp [List.idxOf_cons_ne,h,hv,ih]

theorem nextOccurrence_eq (os : List Occurrence) (o : Fin os.length) :
    EncodedCNFIndependent.nextOccurrence os o.val=(nextEquiv os o).val := by
  have hv : (os.getD o.val (0,(0,false))).2.1=varOf os o := by
    simp [varOf,List.get_eq_getElem]
  let b := block os (varOf os o)
  have ho : o∈b := (mem_block _ _ _).mpr rfl
  have hi : b.idxOf o<b.length := List.idxOf_lt_length_iff.mpr ho
  have hp : 0<b.length := Nat.zero_le _ |>.trans_lt hi
  have hm : (b.idxOf o+1)%b.length<b.length := Nat.mod_lt _ hp
  have he := List.formPerm_apply_getElem b (block_nodup _ _) (b.idxOf o) hi
  rw [List.getElem_idxOf] at he
  unfold EncodedCNFIndependent.nextOccurrence
  rw [hv,←block_values]
  change (b.map Fin.val).getD (((b.map Fin.val).idxOf o.val+1)%(b.map Fin.val).length) 0=_
  rw [idxOf_map_val,List.length_map,List.getD_eq_getElem _ _ (by simpa using hm)]
  simp only [List.getElem_map]
  exact congrArg Fin.val he.symm

#print axioms next_injective
#print axioms same_variable_cycle
#print axioms block_values
#print axioms nextOccurrence_eq
end SourceCountingReduction.CNFOccurrenceCycles
