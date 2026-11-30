import GluonHardness.ComplementaryPrincipalMinors
import Mathlib.LinearAlgebra.Matrix.Permanent

/-! Collapse of the rooted alternating sum of complementary determinant and
permanent minors to a single determinant. -/
noncomputable section
namespace DeterminantCollapse
open Finset Matrix ComplementaryPrincipalMinors
variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

def squared (A : Matrix ι ι K) := A.map (fun x => x^2)
def selector (r : ι) (A : Matrix ι ι K) : K :=
  ∑ s : Finset ι, if r∈s then (-(block A sᶜ)).det*(block A s).permanent else 0

private theorem sign_compl (s : Finset ι) :
    (-1:K)^sᶜ.card=(-1)^Fintype.card ι*(-1)^s.card := by
  rw [← Finset.card_add_card_compl s,pow_add]
  have h : (-1:K)^s.card * (-1)^s.card=1 := by rw [←mul_pow]; simp
  linear_combination -((-1:K)^sᶜ.card)*h

theorem collapse (r : ι) (A : Matrix ι ι K) (l v : ι → K)
    (hu : IsUnit A.det) (hi : A⁻¹=diagonal l * A.transpose * diagonal v)
    (hB : ∀ s : Finset ι,(block A s).det*(block A s).permanent=(block (squared A) s).det) :
    selector r A=(-1)^Fintype.card ι*A.det*
      (except r - diagonal (fun i => l i*v i)*squared A).det := by
  let D := fun i => l i*v i
  let T := diagonal D*squared A
  change _= _ * (except r-T).det
  rw [sub_eq_neg_add,rooted_expansion,Finset.mul_sum]
  unfold selector
  apply sum_congr rfl
  intro s _
  by_cases hr : r∈s
  · simp only [hr,ite_true,Matrix.det_neg,Fintype.card_coe]
    have hc := jacobi A hu sᶜ
    rw [compl_compl,hi,scaled_minor] at hc
    have he : block (-T) s = -(diagonal (fun i : s => D i)*block (squared A) s) := by
      ext i j; simp [T,block,Matrix.diagonal_mul]
    rw [he,Matrix.det_neg,Matrix.det_mul,Matrix.det_diagonal,hc,sign_compl,← hB]
    simp only [Fintype.card_coe,D]
    ring
  · simp [hr]

end DeterminantCollapse
