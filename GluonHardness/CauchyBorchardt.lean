import GluonHardness.BorchardtInterpolation

/-! Borchardt's determinant/permanent identity, proved by induction and
polynomial interpolation without division by a submatrix permanent. -/
noncomputable section
namespace CauchyBorchardt
open Finset Matrix BorchardtInterpolation Polynomial
variable {K : Type*} [Field K] {ι : Type*}

def powerKernel (x y : ι → K) (d : ℕ) : Matrix ι ι K :=
  Matrix.of (fun i j => ((x i-y j)⁻¹)^d)

private def minor {n : ℕ} (x : Fin n → K) (y : Index n → K) (j : Index n) (d : ℕ) :=
  powerKernel x (y ∘ j.succAbove) d

private def detCoeff {n : ℕ} (x : Fin n → K) (y : Index n → K) (d : ℕ) (j : Index n) : K :=
  (-1)^j.val*(minor x y j d).det
private def perCoeff {n : ℕ} (x : Fin n → K) (y : Index n → K) (j : Index n) : K :=
  (minor x y j 1).permanent

private theorem det_row {n : ℕ} (x : Fin n → K) (y : Index n → K) (t : K) (d : ℕ) :
    (powerKernel (Fin.cons t x) y d).det = ∑ j,detCoeff x y d j*((t-y j)⁻¹)^d := by
  rw [Matrix.det_succ_row_zero]
  apply sum_congr rfl
  intro j _
  have sub : (powerKernel (Fin.cons t x) y d).submatrix Fin.succ j.succAbove=minor x y j d := by
    ext i k; simp [minor,powerKernel]
  rw [sub]
  simp [detCoeff,powerKernel,mul_assoc,mul_comm,mul_left_comm]

private theorem per_row {n : ℕ} (x : Fin n → K) (y : Index n → K) (t : K) :
    (powerKernel (Fin.cons t x) y 1).permanent = ∑ j,perCoeff x y j*(t-y j)⁻¹ := by
  rw [Matrix.permanent_succ_row_zero]
  apply sum_congr rfl
  intro j _
  have sub : (powerKernel (Fin.cons t x) y 1).submatrix Fin.succ j.succAbove=minor x y j 1 := by
    ext i k; simp [minor,powerKernel]
  rw [sub]
  simp [perCoeff,powerKernel,mul_comm]

private theorem repeated {n : ℕ} (x : Fin n → K) (y : Index n → K) (i : Fin n) (d : ℕ) :
    (∑ j,detCoeff x y d j*((x i-y j)⁻¹)^d)=0 := by
  rw [←det_row]
  apply Matrix.det_zero_of_row_eq (Fin.succ_ne_zero i).symm
  funext j
  simp [powerKernel]

theorem fin_identity (n : ℕ) (x y : Fin n → K) (hx : Function.Injective x)
    (hy : Function.Injective y) (hxy : ∀ i j,x i≠y j) :
    (powerKernel x y 1).det*(powerKernel x y 1).permanent=(powerKernel x y 2).det := by
  induction n with
  | zero => simp [Matrix.permanent_isEmpty]
  | succ n ih =>
    let u := fun i : Fin n => x i.succ
    have hu : Function.Injective u := hx.comp (Fin.succ_injective _)
    have hcols (j : Index n) : detCoeff u y 1 j * perCoeff u y j=detCoeff u y 2 j := by
      have h := ih u (y ∘ j.succAbove) hu (hy.comp j.succAbove_right_injective)
        (fun i k => hxy i.succ (j.succAbove k))
      simpa only [detCoeff,perCoeff,minor,mul_assoc,h]
    have pol := interpolate u y (detCoeff u y 1) (perCoeff u y) (detCoeff u y 2) hu hy
      (fun i j => hxy i.succ j) hcols (fun i => ⟨by simpa using repeated u y i 1,repeated u y i 2⟩)
    have eq := congrArg (Polynomial.eval (x 0)) pol
    simp only [eval_mul,at_regular _ _ _ _ (hxy 0),pow_one] at eq
    have scale : common y (x 0) ≠ 0 := prod_ne_zero_iff.mpr (fun j _ => sub_ne_zero.mpr (hxy 0 j))
    have h1 : Fin.cons (x 0) u=x := by funext i; exact Fin.cases rfl (fun _ => rfl) i
    rw [←h1,det_row,per_row,det_row]
    simp only [pow_one]
    apply mul_left_cancel₀ (pow_ne_zero 2 scale)
    linear_combination eq

theorem permanent_reindex {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) (A : Matrix β β K) : (A.submatrix e e).permanent=A.permanent := by
  unfold Matrix.permanent
  apply Fintype.sum_equiv e.permCongr
  intro p
  exact (Fintype.prod_equiv e (fun i => A (e (p i)) (e i))
    (fun j => A ((e.permCongr p) j) j) (by intro i; simp))

theorem identity [Fintype ι] [DecidableEq ι] (x y : ι → K) (hx : Function.Injective x)
    (hy : Function.Injective y) (hxy : ∀ i j,x i≠y j) :
    (CauchyMatrixInverse.cauchy x y).det*(CauchyMatrixInverse.cauchy x y).permanent =
      (powerKernel x y 2).det := by
  let e := (Fintype.equivFin ι).symm
  have h := fin_identity _ (x ∘ e) (y ∘ e) (hx.comp e.injective) (hy.comp e.injective)
    (fun i j => hxy (e i) (e j))
  have sub (d : ℕ) : powerKernel (x ∘ e) (y ∘ e) d=(powerKernel x y d).submatrix e e := rfl
  have one : powerKernel x y 1=CauchyMatrixInverse.cauchy x y := by ext; simp [powerKernel,CauchyMatrixInverse.cauchy]
  simpa only [sub,Matrix.det_submatrix_equiv_self,permanent_reindex,one] using h

end CauchyBorchardt
