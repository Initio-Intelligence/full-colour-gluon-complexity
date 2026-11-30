import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-! Explicit inverse of a Cauchy matrix over a field via barycentric interpolation. -/
noncomputable section
namespace CauchyMatrixInverse
open Finset Polynomial Lagrange Matrix
variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

def cauchy (x y : ι → K) : Matrix ι ι K := fun i j => (x i-y j)⁻¹
def productAt (y : ι → K) (t : K) := ∏ j, (t-y j)
def leftFactor (x y : ι → K) (j : ι) := -(productAt x (y j)) * nodalWeight univ y j
def rightFactor (x y : ι → K) (l : ι) := productAt y (x l) * nodalWeight univ x l

private def inverseEntries (x y : ι → K) : Matrix ι ι K := fun j l =>
  productAt y (x l) * nodalWeight univ y j * (Lagrange.basis univ x l).eval (y j)

private theorem prod_ne (v : ι → K) (t : K) (h : ∀ i,t≠v i) : productAt v t ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun i _ => sub_ne_zero.mpr (h i))

private theorem solve (x y : ι → K) (hx : Function.Injective x) (hy : Function.Injective y)
    (hxy : ∀ i j,x i≠y j) : cauchy x y * inverseEntries x y = 1 := by
  ext i l
  let F := Lagrange.basis univ x l
  have hd : F.degree < (univ : Finset ι).card := by
    rw [show F.degree = _ from degree_basis hx.injOn (mem_univ l)]
    exact WithBot.coe_lt_coe.mpr (show (univ : Finset ι).card-1<univ.card from
      Nat.sub_lt (Finset.card_pos.mpr ⟨l,mem_univ l⟩) (by decide))
  have hi := eq_interpolate hy.injOn hd
  have he := eval_interpolate_not_at_node (s := univ) (v := y) (fun j => F.eval (y j))
    (x := x i) (fun j _ => hxy i j)
  rw [← hi, eval_nodal] at he
  have dp := prod_ne y (x i) (hxy i)
  calc
    _ = productAt y (x l) * ∑ j, nodalWeight univ y j * (x i-y j)⁻¹ * F.eval (y j) := by
      simp only [Matrix.mul_apply,cauchy,inverseEntries,Finset.mul_sum,F]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = productAt y (x l) * (F.eval (x i) / productAt y (x i)) := by
      congr 1
      apply (eq_div_iff dp).mpr
      simpa [productAt,mul_comm] using he.symm
    _ = _ := by
      by_cases h : i=l
      · subst l
        simp [F,eval_basis_self hx.injOn (mem_univ i),dp]
      · simp [F,eval_basis_of_ne (Ne.symm h) (mem_univ i),Matrix.one_apply,h]

private theorem entries_factor (x y : ι → K) (hxy : ∀ i j,x i≠y j) :
    inverseEntries x y = diagonal (leftFactor x y) * (cauchy x y).transpose *
      diagonal (rightFactor x y) := by
  ext j l
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
  simp only [inverseEntries,eval_basis_not_at_node (mem_univ l) (hxy l j).symm,
    eval_nodal,leftFactor,rightFactor,productAt,cauchy,Matrix.transpose_apply]
  rw [show y j-x l= -(x l-y j) by ring,inv_neg]
  ring

theorem inverse_factorization (x y : ι → K) (hx : Function.Injective x)
    (hy : Function.Injective y) (hxy : ∀ i j,x i≠y j) :
    (cauchy x y)⁻¹ = diagonal (leftFactor x y) * (cauchy x y).transpose *
      diagonal (rightFactor x y) :=
  (Matrix.inv_eq_right_inv (solve x y hx hy hxy)).trans (entries_factor x y hxy)

theorem factors_nonzero (x y : ι → K) (hx : Function.Injective x)
    (hy : Function.Injective y) (hxy : ∀ i j,x i≠y j) (i : ι) :
    leftFactor x y i ≠ 0 ∧ rightFactor x y i ≠ 0 :=
  ⟨mul_ne_zero (neg_ne_zero.mpr (prod_ne x (y i) (fun j => (hxy j i).symm)))
      (nodalWeight_ne_zero hy.injOn (mem_univ i)),
    mul_ne_zero (prod_ne y (x i) (hxy i)) (nodalWeight_ne_zero hx.injOn (mem_univ i))⟩

theorem principal_nonzero (x y : ι → K) (hx : Function.Injective x)
    (hy : Function.Injective y) (hxy : ∀ i j,x i≠y j) (s : Finset ι) :
    ((cauchy x y).submatrix (fun i : s => i.val) (fun i : s => i.val)).det ≠ 0 :=
  Matrix.det_ne_zero_of_right_inverse (solve (fun i : s => x i.val) (fun i : s => y i.val)
    (hx.comp Subtype.val_injective) (hy.comp Subtype.val_injective) (fun i j => hxy i.val j.val))

end CauchyMatrixInverse
