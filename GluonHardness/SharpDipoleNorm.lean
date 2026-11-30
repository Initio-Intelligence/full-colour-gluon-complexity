import GluonHardness.SplittingChannel
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.Spectrum

/-! Block-matrix Cauchy–Schwarz for the actual adjoint insertions on
arbitrary correlated color states. -/
noncomputable section
namespace Color.SharpDipoleNorm
open DepolarizationMixing DipoleWordBounds LocalChannelPass SplittingChannel Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Kronecker
variable {r : ℕ}
abbrev S (r : ℕ) := StateConfiguration r
abbrev Tall (r : ℕ) := Matrix (S r × ColorIndex) (S r) ℂ
abbrev Block (r : ℕ) := Matrix (S r × ColorIndex) (S r × ColorIndex) ℂ

def embed : StateMatrix r →⋆ₙₐ[ℂ] Block r where
  toFun A := A ⊗ₖ (1 : Matrix ColorIndex ColorIndex ℂ)
  map_zero' := Matrix.zero_kronecker _
  map_add' := fun _ _ => Matrix.add_kronecker ..
  map_mul' A B := by rw [←Matrix.mul_kronecker_mul,one_mul]
  map_smul' := fun _ _ => Matrix.smul_kronecker ..
  map_star' A := by simp [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_kronecker]

def stack (i : Fin r) : Tall r := Matrix.of (fun p y => localAdjoint i p.2 p.1 y)

private theorem stack_star (i : Fin r) (x y : S r) (a : ColorIndex) :
    (stack i).conjTranspose x (y,a)=localAdjoint i a x y :=
  congrFun (congrFun (localAdjoint_hermitian i a) x) y

theorem gram (i : Fin r) : (stack i).conjTranspose*stack i=(3:ℂ) • (1:StateMatrix r) := by
  rw [←localAdjoint_casimir]
  ext x y
  simp only [Matrix.mul_apply,Matrix.sum_apply,Fintype.sum_prod_type,stack_star]
  rw [sum_comm]
  rfl

theorem stack_norm (i : Fin r) : ‖stack i‖=Real.sqrt 3 := by
  have he := l2_opNorm_conjTranspose_mul_self (stack i)
  rw [gram,norm_smul,norm_one,mul_one] at he
  norm_num at he
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤3),Real.sqrt_nonneg 3,norm_nonneg (stack i)]

theorem lifted_product (O : StateMatrix r) (j : Fin r) (y x : S r) (a : ColorIndex) :
    (embed O * stack j) (y,a) x=(O*localAdjoint j a) y x := by
  simp [embed,stack,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.kronecker_apply,Matrix.one_apply,
    mul_ite,ite_mul]

def sandwich (i j : Fin r) (O : StateMatrix r) : StateMatrix r :=
  ∑ a,localAdjoint i a * O * localAdjoint j a

theorem sandwich_factor (i j : Fin r) (O : StateMatrix r) :
    sandwich i j O = (stack i).conjTranspose*(embed O*stack j) := by
  unfold sandwich
  simp_rw [Matrix.mul_assoc]
  ext x y
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [Matrix.sum_apply,stack_star,lifted_product]
  rw [sum_comm]
  rfl

theorem sandwich_norm (i j : Fin r) (O : StateMatrix r) : ‖sandwich i j O‖ ≤ 3*‖O‖ := by
  have hl := NonUnitalStarAlgHom.norm_apply_le (embed (r:=r)) O
  rw [sandwich_factor]
  calc
    _ ≤ ‖(stack i).conjTranspose‖*‖embed O*stack j‖ := l2_opNorm_mul ..
    _ ≤ ‖stack i‖*(‖O‖*‖stack j‖) := by
      rw [l2_opNorm_conjTranspose]
      exact mul_le_mul_of_nonneg_left ((l2_opNorm_mul ..).trans (mul_le_mul_of_nonneg_right hl (norm_nonneg _))) (norm_nonneg _)
    _ = _ := by rw [stack_norm,stack_norm,←mul_assoc,mul_right_comm,Real.mul_self_sqrt (by norm_num : (0:ℝ)≤3)]

theorem dipole_norm (i j : Fin r) (O : StateMatrix r) : ‖dipoleMap i j O‖≤6*‖O‖ := by
  rw [dipoleMap,Finset.sum_add_distrib]
  change ‖sandwich i j O+sandwich j i O‖≤_
  exact (norm_add_le ..).trans (by linarith [sandwich_norm i j O,sandwich_norm j i O])

theorem word_norm (w : List (Fin r×Fin r)) : ‖wordObservable w‖≤(6:ℝ)^w.length := by
  induction w with
  | nil => simp [wordObservable]
  | cons ij w ih =>
    simpa [wordObservable,pow_succ,mul_comm] using
      (dipole_norm ij.1 ij.2 (wordObservable w)).trans (mul_le_mul_of_nonneg_left ih (by norm_num))

end Color.SharpDipoleNorm
