import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-! Complementary principal minors by replacing rows with identity rows.
The argument includes the empty and full subsets. -/
noncomputable section
namespace ComplementaryPrincipalMinors
open Matrix Finset
variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

def block (A : Matrix ι ι K) (s : Finset ι) : Matrix s s K := A.submatrix Subtype.val Subtype.val
def patch (A : Matrix ι ι K) (s : Finset ι) : Matrix ι ι K := Matrix.of (s.piecewise A (1 : Matrix ι ι K))

theorem patch_det (A : Matrix ι ι K) (s : Finset ι) : (patch A s).det=(block A s).det :=
  Matrix.det_piecewise_one_eq_submatrix_det A s

theorem jacobi (A : Matrix ι ι K) (hA : IsUnit A.det) (s : Finset ι) :
    (block A s).det=A.det*(block A⁻¹ sᶜ).det := by
  have hm : patch A⁻¹ sᶜ * A = patch A s := by
    ext i j
    by_cases h : i∈s
    · simpa [Matrix.mul_apply,patch,Finset.piecewise,h] using
        congrArg (fun M : Matrix ι ι K => M i j) (Matrix.one_mul A)
    · simpa [Matrix.mul_apply,patch,Finset.piecewise,h] using
        congrArg (fun M : Matrix ι ι K => M i j) (Matrix.nonsing_inv_mul A hA)
  rw [←patch_det,←hm,Matrix.det_mul,patch_det,mul_comm]

def except (r : ι) : Matrix ι ι K := diagonal (fun i => if i=r then 0 else 1)

theorem rooted_expansion (r : ι) (A : Matrix ι ι K) :
    (A+except r).det=∑ s : Finset ι, if r∈s then (block A s).det else 0 := by
  let D := (Matrix.detRowAlternating : (ι → K) [⋀^ι]→ₗ[K] K)
  calc
    _ = D ((fun i => A i)+(fun i => except r i)) := rfl
    _ = _ := (D.map_add_univ (fun i => A i) (fun i => except r i)).trans ?_
  apply sum_congr rfl
  intro s _
  by_cases h : r∈s
  · rw [if_pos h,←patch_det]
    change Matrix.det (Matrix.of (s.piecewise A (except r)))=_
    congr 1
    ext i j
    by_cases hi : i∈s
    · simp [patch,Finset.piecewise,hi]
    · have hn : i≠r := fun he => hi (he ▸ h)
      simp [patch,except,Finset.piecewise,hi,Matrix.diagonal_apply,Matrix.one_apply,hn]
  · rw [if_neg h]
    change Matrix.det (Matrix.of (s.piecewise A (except r)))=0
    apply Matrix.det_eq_zero_of_row_eq_zero r
    intro j
    simp [Finset.piecewise,h,except,Matrix.diagonal_apply]

theorem scaled_minor (A : Matrix ι ι K) (l r : ι → K) (s : Finset ι) :
    (block (diagonal l * A.transpose * diagonal r) s).det=
      (∏ i : s,l i*r i)*(block A s).det := by
  have he : block (diagonal l * A.transpose * diagonal r) s =
      diagonal (fun i : s => l i)* (block A s).transpose *diagonal (fun i : s => r i) := by
    ext i j
    simp [block,Matrix.mul_diagonal,Matrix.diagonal_mul]
  rw [he,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,Matrix.det_diagonal,Matrix.det_diagonal,
    Finset.prod_mul_distrib]
  ring

end ComplementaryPrincipalMinors
