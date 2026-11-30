import GluonHardness.AdjointScalarKernel
import GluonHardness.TensorProductAlgebra

/-! Fully inclusive independent one-parent clusters at fixed parent spins,
using the actual adjoint generators. -/
noncomputable section
namespace Color.IndependentCollinearKernels
open ThreeLayerTrace DipoleWordBounds DepolarizationMixing AdjointColor AdjointScalarKernel
open scoped BigOperators Matrix

variable {r : ℕ} {D : Fin r → Type*} [∀ i,Fintype (D i)]

def joined (U : (i : Fin r) → Matrix (D i) ColorIndex ℂ) :
    Matrix ((i : Fin r) → D i) (StateConfiguration r) ℂ :=
  fun d c => ∏ i,U i (d i) (c i)

theorem joined_gram (U V : (i : Fin r) → Matrix (D i) ColorIndex ℂ) :
    (joined U)ᴴ * joined V = tensorProduct (fun i => (U i)ᴴ * V i) := by
  ext c c'
  simp only [joined,tensorProduct,Matrix.mul_apply,Matrix.conjTranspose_apply,
    star_prod,← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun (i : Fin r) (a : D i) => star (U i a (c i))*V i a (c' i))).symm

def weight (U V : (i : Fin r) → Matrix (D i) ColorIndex ℂ) :=
  ∏ i, ((U i)ᴴ * V i).trace / 8

theorem independent_scalar (U V : (i : Fin r) → Matrix (D i) ColorIndex ℂ)
    (T : (i : Fin r) → ColorIndex → Matrix (D i) (D i) ℂ)
    (hh : ∀ i a,(T i a)ᴴ=T i a)
    (hu : ∀ i a,T i a*U i=U i*adjointMatrix a)
    (hv : ∀ i a,T i a*V i=V i*adjointMatrix a) :
    (joined U)ᴴ * joined V = weight U V • (1 : StateMatrix r) := by
  rw [joined_gram]
  have h (i) := inclusive_covariant_kernel (U i) (V i) (T i) (hh i) (hu i) (hv i)
  have hs : (fun i => (U i)ᴴ*V i) =
      (fun i => (((U i)ᴴ*V i).trace / 8) • (1:Local)) := funext h
  rw [hs]
  conv_rhs => rw [←tensorProduct_one r]
  ext c c'
  simp only [tensorProduct,weight,Matrix.smul_apply,smul_eq_mul,Finset.prod_mul_distrib]

theorem hard_gram {A : Type*} (C : Matrix (StateConfiguration r) A ℂ)
    (U V : (i : Fin r) → Matrix (D i) ColorIndex ℂ)
    (T : (i : Fin r) → ColorIndex → Matrix (D i) (D i) ℂ)
    (hh : ∀ i a,(T i a)ᴴ=T i a) (hu : ∀ i a,T i a*U i=U i*adjointMatrix a)
    (hv : ∀ i a,T i a*V i=V i*adjointMatrix a) :
    (joined U * C)ᴴ * (joined V * C) = weight U V • (Cᴴ*C) := by
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (joined U)ᴴ,
    independent_scalar U V T hh hu hv, Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul]

/-- Expand also the spin-dependent hard coefficients. The full hard color
Gram matrix survives in every entry of the final spin contraction. -/
theorem hard_spin_contraction {A H : Type*} [Fintype H] (C : Matrix (StateConfiguration r) A ℂ)
    (F : H → (i : Fin r) → Matrix (D i) ColorIndex ℂ)
    (T : (i : Fin r) → ColorIndex → Matrix (D i) (D i) ℂ)
    (hh : ∀ i a,(T i a)ᴴ=T i a) (hu : ∀ h i a,T i a*F h i=F h i*adjointMatrix a)
    (coeff : A → H → ℂ) (a b : A) :
    (∑ h,∑ j,star (coeff a h) * (((joined (F h)*C)ᴴ * (joined (F j)*C)) a b) * coeff b j) =
      (Cᴴ*C) a b * ∑ h,∑ j, star (coeff a h) * weight (F h) (F j) * coeff b j := by
  simp only [hard_gram C _ _ T hh (hu _) (hu _),Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro h _
  apply Finset.sum_congr rfl; intro j _; ring

theorem only_scalar_projectors {s : ℂ} {P : Local} (hs : P=s • 1) (hp : P*P=P) :
    P=0 ∨ P=1 := by
  rw [hs,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,smul_smul] at hp
  have h := congrArg (fun M : Local => M 0 0) hp
  simp only [Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one] at h
  have hh : s*(s-1)=0 := by linear_combination h
  rcases mul_eq_zero.mp hh with h|h
  · simp [hs,h]
  · simp [hs,sub_eq_zero.mp h]

#print axioms independent_scalar
#print axioms hard_spin_contraction
end Color.IndependentCollinearKernels
