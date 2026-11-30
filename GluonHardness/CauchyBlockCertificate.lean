import GluonHardness.ColorBlockDiagonal
import GluonHardness.MatrixUnitCycleKernel

/-! Square Cauchy blocks, with independent row and column permutations.
The certificate gives both the right inverse and the squared determinant. -/
noncomputable section
namespace CauchyBlockCertificate
open Matrix Equiv Finset ColorBlockDiagonal
variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
def sq (A : Matrix ι ι K) := A.map (fun z => z^2)

structure Certificate (A : Matrix ι ι K) where
  left : ι → K
  right : ι → K
  inverse : A*(diagonal left*A.transpose*diagonal right)=1
  borchardt : A.det*A.permanent=(sq A).det

theorem Certificate.det_ne {A : Matrix ι ι K} (c : Certificate A) : A.det≠0 :=
  Matrix.det_ne_zero_of_right_inverse c.inverse

theorem Certificate.inverse_eq {A : Matrix ι ι K} (c : Certificate A) :
    A⁻¹=diagonal c.left*A.transpose*diagonal c.right := Matrix.inv_eq_right_inv c.inverse

def scalar (x y : ι → K) (hx : Function.Injective x) (hy : Function.Injective y)
    (hxy : ∀ i j,x i≠y j) : Certificate (CauchyMatrixInverse.cauchy x y) where
  left := CauchyMatrixInverse.leftFactor x y
  right := CauchyMatrixInverse.rightFactor x y
  inverse := by
    rw [←CauchyMatrixInverse.inverse_factorization x y hx hy hxy]
    apply Matrix.mul_nonsing_inv
    have h := CauchyMatrixInverse.principal_nonzero x y hx hy hxy univ
    let e : (univ : Finset ι) ≃ ι := ⟨Subtype.val,(fun j => ⟨j,mem_univ _⟩),(fun _ => rfl),(fun _ => rfl)⟩
    rw [show (CauchyMatrixInverse.cauchy x y).submatrix (fun i : (univ : Finset ι) => i.val) (fun i => i.val)=
        (CauchyMatrixInverse.cauchy x y).submatrix e e from rfl,Matrix.det_submatrix_equiv_self] at h
    exact isUnit_iff_ne_zero.mpr h
  borchardt := CauchyBorchardt.identity x y hx hy hxy

def family {κ : Type*} [Fintype κ] [LinearOrder κ] {β : κ → Type*}
    [∀ c,Fintype (β c)] [∀ c,DecidableEq (β c)] (A : ∀ c,Matrix (β c) (β c) K)
    (cert : ∀ c,Certificate (A c)) : Certificate (blockDiagonal' A) where
  left i := (cert i.1).left i.2
  right i := (cert i.1).right i.2
  inverse := by
    rw [←Matrix.blockDiagonal'_diagonal (fun c => (cert c).left),←Matrix.blockDiagonal'_diagonal (fun c => (cert c).right),Matrix.blockDiagonal'_transpose]
    simp only [←Matrix.blockDiagonal'_mul,(cert _).inverse]
    exact Matrix.blockDiagonal'_one
  borchardt := by
    rw [det_blocks,permanent_blocks,← Finset.prod_mul_distrib]
    simp only [(cert _).borchardt]
    unfold sq
    rw [Matrix.blockDiagonal'_map A (fun z => z^2) (by simp),det_blocks]

private theorem per_independent {α : Type*} [Fintype α] [DecidableEq α]
    (u v : ι ≃ α) (A : Matrix α α K) : (A.submatrix u v).permanent=A.permanent := by
  have he : A.submatrix u v=(A.submatrix v v).submatrix (u.trans v.symm) id := by ext; simp
  rw [he,Matrix.permanent_permute_cols,CauchyBorchardt.permanent_reindex]

def transport {α : Type*} [Fintype α] [DecidableEq α] (u v : ι ≃ α)
    (A : Matrix α α K) (h : Certificate A) : Certificate (A.submatrix u v) where
  left := h.left ∘ v
  right := h.right ∘ u
  inverse := by
    rw [←Matrix.submatrix_diagonal_equiv,←Matrix.submatrix_diagonal_equiv]
    change A.submatrix u v*((diagonal h.left).submatrix v v * A.transpose.submatrix v u *
      (diagonal h.right).submatrix u u)=1
    simp only [Matrix.submatrix_mul_equiv,h.inverse,Matrix.submatrix_one_equiv]
  borchardt := by
    rw [per_independent]
    change (A.reindex u.symm v.symm).det*A.permanent=((sq A).reindex u.symm v.symm).det
    rw [Matrix.det_reindex,Matrix.det_reindex,mul_assoc,h.borchardt]

end CauchyBlockCertificate
