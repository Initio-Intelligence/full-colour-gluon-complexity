import GluonHardness.CauchyMatrixInverse
import Complexity.Foundations.Data.Matrix.Permanent

/-! Row interpolation for the squared Cauchy determinant. At the column
nodes only one cofactor survives. At each other row node both determinants
have a repeated row. These evaluations determine a degree-2n polynomial. -/
noncomputable section
namespace BorchardtInterpolation
open Finset Polynomial Matrix
variable {K : Type*} [Field K] {n : ℕ}
abbrev Index (n : ℕ) := Fin (n+1)

def weight (y : Index n → K) (j : Index n) : K[X] :=
  ∏ k ∈ univ.erase j,(X-C (y k))
def rowPoly (y v : Index n → K) (d : ℕ) : K[X] :=
  ∑ j,C (v j)*(weight y j)^d

theorem row_degree (y v : Index n → K) (d : ℕ) : (rowPoly y v d).natDegree ≤ n*d := by
  apply natDegree_sum_le_of_forall_le
  intro j _
  have h : (weight y j).natDegree ≤ n := by
    calc
      _ ≤ ∑ k ∈ univ.erase j,(X-C (y k)).natDegree := natDegree_prod_le _ _
      _ = _ := by simp
  calc
    _ ≤ (C (v j)).natDegree + ((weight y j)^d).natDegree := natDegree_mul_le
    _ ≤ n*d := by simp only [natDegree_C,zero_add,natDegree_pow]; simpa only [Nat.mul_comm n d] using Nat.mul_le_mul_left d h

theorem at_column (y v : Index n → K) (d : ℕ) (hd : d≠0) (j : Index n) :
    (rowPoly y v d).eval (y j) = v j*((weight y j).eval (y j))^d := by
  simp only [rowPoly,eval_finsetSum,eval_mul,eval_C,eval_pow]
  apply sum_eq_single j
  · intro k _ h
    have hz : (weight y k).eval (y j)=0 := by
      simp only [weight,eval_prod,eval_sub,eval_X,eval_C]
      exact prod_eq_zero (mem_erase.mpr ⟨h.symm,mem_univ j⟩) (sub_self _)
    simp [hz,hd]
  · simp

def common (y : Index n → K) (t : K) := ∏ k,(t-y k)

theorem at_regular (y v : Index n → K) (d : ℕ) (t : K) (ht : ∀ j,t≠y j) :
    (rowPoly y v d).eval t = (common y t)^d * ∑ j,v j*((t-y j)⁻¹)^d := by
  have hw (j : Index n) : (weight y j).eval t = common y t*(t-y j)⁻¹ := by
    simp only [weight,eval_prod,eval_sub,eval_X,eval_C]
    rw [common,←Finset.prod_erase_mul _ _ (mem_univ j),mul_assoc,mul_inv_cancel₀ (sub_ne_zero.mpr (ht j)),mul_one]
  simp only [rowPoly,eval_finsetSum,eval_mul,eval_C,eval_pow,hw,mul_pow,Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  ring

theorem interpolate (x : Fin n → K) (y v w u : Index n → K)
    (hx : Function.Injective x) (hy : Function.Injective y) (hxy : ∀ i j,x i≠y j)
    (columns : ∀ j,v j*w j=u j)
    (rows : ∀ i,(∑ j,v j*(x i-y j)⁻¹)=0 ∧ (∑ j,u j*((x i-y j)⁻¹)^2)=0) :
    rowPoly y v 1 * rowPoly y w 1 = rowPoly y u 2 := by
  let nodes : Fin n ⊕ Index n → K := Sum.elim x y
  have hi : Function.Injective nodes := by
    intro a b
    cases a with
    | inl a =>
      cases b with
      | inl b => exact fun h => congrArg Sum.inl (hx h)
      | inr b => exact fun h => False.elim (hxy a b h)
    | inr a =>
      cases b with
      | inr b => exact fun h => congrArg Sum.inr (hy h)
      | inl b => exact fun h => False.elim (hxy b a h.symm)
  have deg (f : K[X]) (hf : f.natDegree≤2*n) : f.degree < (univ : Finset (Fin n ⊕ Index n)).card := by
    apply degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr _)
    simp [Index]; omega
  apply Polynomial.eq_of_degrees_lt_of_eval_index_eq univ hi.injOn
  · apply deg
    exact natDegree_mul_le.trans (by have := row_degree y v 1; have := row_degree y w 1; omega)
  · apply deg
    simpa [Nat.mul_comm] using row_degree y u 2
  · intro j _
    cases j with
    | inr j =>
      change _ = (rowPoly y u 2).eval (y j)
      simp only [nodes,Sum.elim_inr,eval_mul,at_column _ _ _ (by decide : 1≠0),
        at_column _ _ _ (by decide : 2≠0),pow_one]
      rw [←columns]
      ring
    | inl i =>
      simp only [nodes,Sum.elim_inl,eval_mul,at_regular _ _ _ _ (hxy i),pow_one,(rows i).1,(rows i).2,
        mul_zero,zero_mul]

end BorchardtInterpolation
