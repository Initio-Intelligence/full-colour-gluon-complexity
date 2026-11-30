import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic

/-! Dense pivoted elimination with one materialized smaller matrix per step.
Each updated entry uses one division, one multiplication and one subtraction. -/
namespace DensePivotDeterminant
open Matrix Equiv Finset
variable {K : Type} [Field K] [DecidableEq K] {n : ℕ}
abbrev Dense (K : Type) (n : ℕ) := Vector (Vector K n) n
def pack (A : Matrix (Fin n) (Fin n) K) : Dense K n := Vector.ofFn (fun i => Vector.ofFn (A i))
def unpack (A : Dense K n) : Matrix (Fin n) (Fin n) K := Matrix.of (fun i j => A[i][j])
@[simp] theorem unpack_pack (A : Matrix (Fin n) (Fin n) K) : unpack (pack A)=A := by ext; simp [pack,unpack]
def reduced (A : Matrix (Fin (n+1)) (Fin (n+1)) K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of (fun i j => A i.succ j.succ - (A i.succ 0/A 0 0)*A 0 j.succ)

theorem eliminate (A : Matrix (Fin (n+1)) (Fin (n+1)) K) (ha : A 0 0≠0) :
    A.det=A 0 0*(reduced A).det := by
  let L : Matrix (Fin (n+1)) (Fin (n+1)) K := Matrix.of (fun i j =>
    if i=0 then 0 else if j=0 then -(A i 0/A 0 0) else 0)
  let E := 1+L
  have hd : E.det=1 := by
    have ht : E.IsLowerTriangular := by
      intro i j hij
      have hn : j≠0 := by intro h; subst j; exact (Fin.not_lt_zero i hij)
      have hne : i≠j := ne_of_lt hij
      simp [E,L,Matrix.one_apply,hne,hn]
    rw [Matrix.det_of_isLowerTriangular E ht]
    apply prod_eq_one
    intro i _
    by_cases h : i=0 <;> simp [E,L,h]
  have entry (i j : Fin (n+1)) : (E*A) i j=A i j+(if i=0 then 0 else -(A i 0/A 0 0)*A 0 j) := by
    rw [show E=1+L by rfl,Matrix.add_mul,Matrix.one_mul,Matrix.add_apply,Matrix.mul_apply]
    by_cases h : i=0 <;> simp [L,h,ite_mul]
  have he : ((E*A).submatrix Fin.succ Fin.succ)=reduced A := by
    ext i j; simp [entry,reduced,sub_eq_add_neg]
  have hdet : (E*A).det=A.det := by rw [Matrix.det_mul,hd,one_mul]
  rw [←hdet,Matrix.det_succ_column_zero,Finset.sum_eq_single 0]
  · simp [entry,he]
  · intro i _ hi
    simp [entry,hi,ha,div_mul_cancel₀]
  · simp

def swapped (A : Dense K (n+1)) (i : Fin (n+1)) :=
  (unpack A).submatrix (Equiv.swap 0 i) id

def pivot (A : Dense K (n+1)) :=
  (List.finRange (n+1)).find? (fun i => decide (A[i][0]≠0))

def run : (n : ℕ) → Dense K n → K × ℕ
  | 0,_ => (1,0)
  | n+1,A => match pivot A with
    | none => (0,n+1)
    | some i =>
      let B := swapped A i
      let next := run n (pack (reduced B))
      let v := B 0 0*next.1
      ((if i=0 then v else -v),next.2+3*n^2+(n+1)+2)

theorem correct (A : Dense K n) : (run n A).1=(unpack A).det := by
  induction n with
  | zero => simp [run]
  | succ n ih =>
    simp only [run]
    split
    next hp =>
      symm
      apply Matrix.det_eq_zero_of_column_eq_zero 0
      intro i
      have h := List.find?_eq_none.mp hp i (List.mem_finRange i)
      simpa [unpack] using h
    next i hp =>
      have h : A[i][0] ≠ 0 := by simpa using List.find?_some hp
      have hb : swapped A i 0 0 ≠ 0 := by simpa [swapped,unpack] using h
      rw [ih,unpack_pack,←eliminate _ hb]
      have hs := Matrix.det_permute (Equiv.swap 0 i) (unpack A)
      change (swapped A i).det=_ at hs
      by_cases hi : i=0
      · subst i; simpa [swapped] using hs
      · simp [hi,hs,Perm.sign_swap (Ne.symm hi)]

theorem work (A : Dense K n) : (run n A).2≤4*(n+1)^3 := by
  induction n with
  | zero => simp [run]
  | succ n ih =>
    simp only [run]
    split
    next _ => simp; nlinarith [Nat.zero_le (n^2), Nat.zero_le (n^3)]
    next i _ =>
      have h := ih (pack (reduced (swapped A i)))
      simp only
      nlinarith [Nat.zero_le (n^2)]

end DensePivotDeterminant
