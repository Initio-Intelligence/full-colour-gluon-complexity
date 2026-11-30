import GluonHardness.ActualClassedRecovery
import Mathlib.Tactic.FinCases

namespace SourceCountingReduction.ActualClassedRecovery
open scoped BigOperators

def tupleEquiv (α : Type) : Seven α ≃ (Fin 7 → α) where
  toFun t := ![t.1,t.2.1,t.2.2.1,t.2.2.2.1,t.2.2.2.2.1,t.2.2.2.2.2.1,t.2.2.2.2.2.2]
  invFun f := (f 0,f 1,f 2,f 3,f 4,f 5,f 6)
  left_inv := by rintro ⟨a,b,c,d,e,f,g⟩; rfl
  right_inv := by intro f; funext i; fin_cases i <;> rfl

def naturalTuple {B : Nat} (t : Seven (Fin B)) : Seven Nat :=
  (t.1.val,t.2.1.val,t.2.2.1.val,t.2.2.2.1.val,t.2.2.2.2.1.val,t.2.2.2.2.2.1.val,t.2.2.2.2.2.2.val)

theorem digit_naturalTuple {B : Nat} (t : Seven (Fin B)) (i : Fin 7) :
    digit (naturalTuple t) i=((tupleEquiv (Fin B)) t i).val := by fin_cases i <;> rfl

theorem sum_product_list {α β : Type} (s : List α) (t : List β) (F : α × β → Rat) :
    ((s ×ˢ t).map F).sum=(s.map (fun a => (t.map (fun b => F (a,b))).sum)).sum := by
  induction s with
  | nil => simp
  | cons a s ih => simp [ih,Function.comp_def]

theorem sum_range_map (B : Nat) (F : Nat → Rat) :
    ((List.range B).map F).sum=∑ i : Fin B,F i.val := by
  have hh : List.range B=List.ofFn (fun i : Fin B => i.val) := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp
  rw [hh,List.map_ofFn,List.sum_ofFn]
  rfl

theorem box_sum_tuples (B : Nat) (F : Seven Nat → Rat) :
    ((box B).map F).sum=∑ t : Seven (Fin B),F (naturalTuple t) := by
  simp only [box,sum_product_list,sum_range_map,Fintype.sum_prod_type,naturalTuple]

theorem box_sum (B : Nat) (F : (Fin 7 → Nat) → Rat) :
    ((box B).map (fun d => F (digit d))).sum=∑ d : Fin 7 → Fin B,F (fun i => (d i).val) := by
  rw [box_sum_tuples]
  have h := (tupleEquiv (Fin B)).sum_comp (fun d => F (fun i => (d i).val))
  simpa only [←digit_naturalTuple] using h

theorem exponent_eq (B : Nat) (d : Seven Nat) : exponent B d=∑ i : Fin 7,B^i.val*digit d i := by
  simp [exponent,Fin.sum_univ_succ,digit]
  omega

theorem box_length (B : Nat) : (box B).length=B^7 := by
  simp only [box,List.length_product,List.length_range]
  ring

#print axioms digit_naturalTuple
#print axioms sum_product_list
#print axioms sum_range_map
#print axioms box_sum_tuples
#print axioms box_sum
#print axioms exponent_eq
#print axioms box_length
end SourceCountingReduction.ActualClassedRecovery
