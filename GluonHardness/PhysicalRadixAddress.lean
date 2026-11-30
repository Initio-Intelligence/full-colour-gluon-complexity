import GluonHardness.BoundedRegisterEvaluator
import Complexity.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv

namespace Color.PhysicalRadixAddress
open ColoredArrayConvolution ColoredRankedConvolution
open Turing.MultiTapeTM
set_option maxHeartbeats 1200000

def digit (x : Option (Fin 16)) := ((finSuccEquiv 16).symm x).val

def index : (n : ℕ) → Word 16 n ≃ Fin (17^n)
  | 0 => {toFun := fun _ => 0,invFun := fun _ => Fin.elim0,
          left_inv := fun x => Subsingleton.elim _ _,right_inv := fun i => by change (0 : Fin 1)=i; exact Subsingleton.elim _ _}
  | n+1 =>
    (Fin.consEquiv (fun _ : Fin (n+1) => Option (Fin 16))).symm |>.trans
    (Equiv.prodCongr (finSuccEquiv 16).symm (index n)) |>.trans
    (Equiv.prodComm ..) |>.trans finProdFinEquiv |>.trans (finCongr (pow_succ 17 n).symm)

theorem index_cons {n} (x : Word 16 n) (a : Option (Fin 16)) :
    (index (n+1) (Fin.cons a x)).val=digit a+17*(index n x).val := by
  rfl

def atDigit (a i : ℕ) := (a / 17^i)%17
def erase (a i : ℕ) := a-atDigit a i*17^i

theorem at_index {n} (x : Word 16 n) (i : Fin n) :
    atDigit (index n x).val i.val = digit (x i) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    obtain ⟨⟨a,y⟩,rfl⟩ := (Fin.consEquiv (fun _ : Fin (n+1) => Option (Fin 16))).surjective x
    change atDigit (index (n+1) (Fin.cons a y)).val i.val=digit ((Fin.cons a y : Word 16 (n+1)) i)
    rw [index_cons]
    have hd : digit a<17 := ((finSuccEquiv 16).symm a).isLt
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [atDigit,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hd]
    · change ((digit a+17*(index n y).val) /17^(j.val+1))%17=digit (y j)
      rw [pow_succ',←Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (by decide : 0<17),
        Nat.div_eq_of_lt hd,Nat.zero_add]
      exact ih y j

theorem index_sum {n} (x : Word 16 n) : (index n x).val=∑ i : Fin n,digit (x i)*17^i.val := by
  induction n with
  | zero => simp [index]
  | succ n ih =>
    obtain ⟨⟨a,y⟩,rfl⟩ := (Fin.consEquiv (fun _ : Fin (n+1) => Option (Fin 16))).surjective x
    change (index (n+1) (Fin.cons a y)).val=_
    rw [index_cons,Fin.sum_univ_succ,ih,Finset.mul_sum]
    simp only [Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ,Fin.val_zero,Fin.val_succ,pow_zero,mul_one,pow_succ]
    congr 1; apply Finset.sum_congr rfl; intro i hi; ring

theorem erase_index {n} (x : Word 16 n) (i : Fin n) :
    erase (index n x).val i.val = (index n (Function.update x i none)).val := by
  rw [erase,at_index,index_sum,index_sum]
  let f (j : Fin n) := digit (x j)*17^j.val
  have he : (fun j => digit (Function.update x i none j)*17^j.val) = Function.update f i 0 := by
    funext j; by_cases h : j=i <;> simp [h,f,digit,Function.update_of_ne]
  rw [he,Finset.sum_update_of_mem (Finset.mem_univ i)]
  have h := Finset.sum_erase_add (f:=f) Finset.univ (Finset.mem_univ i)
  change (∑ j,f j)-f i=_
  simp only [Finset.sdiff_singleton_eq_erase,Nat.zero_add,Nat.add_zero]; omega

def rank (n a : ℕ) := ((List.range n).filter (fun i => atDigit a i≠0)).length

theorem rank_index {n} (x : Word 16 n) : rank n (index n x).val=(support x).card := by
  have he : (List.range n).filter (fun i => atDigit (index n x).val i≠0) =
      ((List.finRange n).filter (fun i => x i≠none)).map Fin.val := by
    have hr : (List.finRange n).map Fin.val=List.range n := by
      apply List.ext_getElem <;> simp
    rw [←hr,List.filter_map]
    congr 1
    apply List.filter_congr; intro i _
    simp only [Function.comp_apply,at_index]; cases h : x i <;> simp [digit]
  rw [rank,he,List.length_map,←List.toFinset_card_of_nodup (List.nodup_finRange n |>.filter _)]
  congr 1; ext i; simp [support]

theorem index_bits {n} (a : Fin (17^n)) : (encNat a.val).length≤5*n := by
  have ha := a.isLt
  have h : 17^n≤(2^5)^n := Nat.pow_le_pow_left (by decide) n
  have hs : a.val.size≤5*n := Nat.size_le.mpr ((ha.trans_le h).trans_eq (pow_mul ..).symm)
  simpa [encNat_apply,Nat.size_eq_bits_len] using hs

end Color.PhysicalRadixAddress
