import GluonHardness.GadgetPowers
import GluonHardness.AdjointColor
import Mathlib.Basic.Complex.BigOperators

/-!
# The concrete adjoint depolarizing kernel

The kernel is defined from the actual checked `G` table and identified with
`X/12`. Its five-sector action and powers are derived from finite tensor
certificates and the actual normalized projectors.
-/

namespace Color.Depolarization

open GadgetPowers

/-- The actual `G`-contraction kernel, with its adjoint normalization. -/
noncomputable def phiKernel : RealTensor4 := fun a b c d =>
  (∑ e : ColorIndex, interpret (G a c e) * interpret (G b d e)) / 12

theorem phiKernel_eq_X :
    phiKernel = fun a b c d => interpretTensor X a b c d / 12 := by
  funext a b c d
  simp [phiKernel, interpretTensor, X, interpret_sum8_finset, interpret_mul]

noncomputable def phiMatrix : Matrix PairIndex PairIndex ℝ := tensorMatrix phiKernel

theorem phiMatrix_eq_X :
    phiMatrix = (1 / 12 : ℝ) • tensorMatrix (interpretTensor X) := by
  ext i j
  rw [phiMatrix, phiKernel_eq_X]
  simp [tensorMatrix, div_eq_mul_inv, mul_comm]

private def xSpectralRHS : Tensor4 :=
  tensorAdd (tensorScale 12 Q0)
    (tensorAdd (tensorScale (-4) Q2) (tensorAdd (tensorScale 6 Q3) (tensorScale 6 Q4)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- A finite exact certificate for the spectrum of the actual two-vertex tensor. -/
theorem X_spectral_scaled : tensorScale 120 X = xSpectralRHS := by
  rw [X_checked]
  have h : ∀ a b c d : ColorIndex,
      tensorScale 120 XTable a b c d = xSpectralRHS a b c d := by decide +kernel
  funext a b c d
  exact h a b c d

/-- Eigenvalues in the order `(1,20,27,8s,8a)`. -/
noncomputable def phiEigenvalue (j : Fin 5) : ℝ :=
  match j.val with
  | 0 => 1
  | 1 => 0
  | 2 => -(1 / 3)
  | _ => 1 / 2

/-- The actual kernel has the displayed five-sector decomposition. -/
theorem phiMatrix_decomposition :
    phiMatrix = ∑ j : Fin 5, phiEigenvalue j • projectorMatrix j := by
  have hs := congrArg (fun A : Tensor4 => tensorMatrix (interpretTensor A)) X_spectral_scaled
  simp only [xSpectralRHS, tensorMatrix_interpret_scale, tensorMatrix_interpret_add] at hs
  rw [phiMatrix_eq_X]
  ext i j
  have he := congrFun (congrFun hs i) j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at he
  simp only [Fin.sum_univ_five, phiEigenvalue, projectorMatrix, scaledProjector,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  norm_num at he ⊢
  linarith

private theorem tensorMatrix_interpret_zero :
    tensorMatrix (interpretTensor zeroTensor) = (0 : Matrix PairIndex PairIndex ℝ) := by
  ext i j
  simp [tensorMatrix, interpretTensor, zeroTensor, interpret]

/-- Orthogonality of the actual normalized projectors, transported from the exact certificate. -/
theorem projectorMatrix_mul (i j : Fin 5) :
    projectorMatrix i * projectorMatrix j = if i = j then projectorMatrix i else 0 := by
  have hq := congrArg (fun A : Tensor4 => tensorMatrix (interpretTensor A))
    (scaled_projector_orthogonality i j)
  by_cases hij : i = j
  · simp only [hij, if_true, tensorMatrix_interpret_compose,
      tensorMatrix_interpret_scale] at hq
    subst i
    simp only [if_true, projectorMatrix, Matrix.smul_mul, Matrix.mul_smul, hq, smul_smul]
    norm_num
  · simp only [if_neg hij, tensorMatrix_interpret_compose,
      tensorMatrix_interpret_zero] at hq
    simp only [if_neg hij, projectorMatrix, Matrix.smul_mul, Matrix.mul_smul, hq,
      smul_zero]

/-- Concrete eigenaction: no assumed channel spectrum occurs in the hypotheses. -/
theorem phiMatrix_eigenaction (j : Fin 5) :
    phiMatrix * projectorMatrix j = phiEigenvalue j • projectorMatrix j := by
  rw [phiMatrix_decomposition, Finset.sum_mul]
  simp [projectorMatrix_mul]

/-- The exact channel power formula, including the zero power. -/
theorem phiMatrix_power (k : ℕ) :
    phiMatrix ^ k = ∑ j : Fin 5, phiEigenvalue j ^ k • projectorMatrix j :=
  matrix_power_of_eigenaction phiMatrix projectorMatrix phiEigenvalue
    projectorMatrix_sum phiMatrix_eigenaction k

/-- At positive powers the zero-eigenvalue sector vanishes exactly. -/
theorem phiMatrix_power_succ (k : ℕ) :
    phiMatrix ^ (k + 1) = projectorMatrix 0 +
      (-(1 / 3 : ℝ)) ^ (k + 1) • projectorMatrix 2 +
      (1 / 2 : ℝ) ^ (k + 1) • (projectorMatrix 3 + projectorMatrix 4) := by
  rw [phiMatrix_power, Fin.sum_univ_five]
  simp [phiEigenvalue, smul_add, add_assoc]

/-- The same power identity for actual repeated four-index contractions. -/
theorem phiTensor_power (k : ℕ) :
    TensorNetwork.ofCurried (realTensorPower phiKernel k) =
      TensorNetwork.mixture (fun j => phiEigenvalue j ^ k) localProjectors := by
  have hs : (∑ j : Fin 5, tensorMatrix (normalizedProjector j)) = 1 := by
    simpa only [normalizedProjector, tensorMatrix_matrixTensor] using projectorMatrix_sum
  have ha : ∀ j : Fin 5,
      tensorMatrix phiKernel * tensorMatrix (normalizedProjector j) =
        phiEigenvalue j • tensorMatrix (normalizedProjector j) := by
    intro j
    simpa only [normalizedProjector, tensorMatrix_matrixTensor, phiMatrix] using
      phiMatrix_eigenaction j
  change TensorNetwork.ofCurried (realTensorPower phiKernel k) =
    TensorNetwork.mixture (fun j => phiEigenvalue j^k)
      (fun j => TensorNetwork.ofCurried (normalizedProjector j))
  exact tensor_power_of_eigenaction phiKernel normalizedProjector phiEigenvalue hs ha k

/-- Every non-singlet spectral weight has absolute value at most one half. -/
theorem nonSinglet_eigenvalue_bound (j : Fin 5) (hj : j ≠ 0) :
    |phiEigenvalue j| ≤ (1 / 2 : ℝ) := by
  fin_cases j <;> norm_num [phiEigenvalue] at *

/-- The two adjoint-generator entries have exactly the required real kernel sign. -/
theorem adjoint_pair_entry (e a b c d : ColorIndex) :
    AdjointColor.adjointMatrix e a c * AdjointColor.adjointMatrix e d b =
      ((interpret (G a c e) * interpret (G b d e) / 4 : ℝ) : ℂ) := by
  rw [AdjointColor.adjointMatrix_eq, AdjointColor.adjointMatrix_eq,
    AdjointColor.real_G_cyclic e a c, AdjointColor.real_G_swap_last e b d,
    AdjointColor.real_G_cyclic e b d]
  push_cast
  ring_nf
  simp [Complex.I_sq]
  ring

/-- The actual Hermitian adjoint-generator conjugation kernel equals `Phi`. -/
theorem adjoint_kernel (a b c d : ColorIndex) :
    (∑ e : ColorIndex,
      AdjointColor.adjointMatrix e a c * AdjointColor.adjointMatrix e d b) / 3 =
        (phiKernel a b c d : ℂ) := by
  simp only [adjoint_pair_entry, phiKernel, Complex.ofReal_div, Complex.ofReal_sum,
    Complex.ofReal_mul, Complex.ofReal_ofNat]
  rw [← Finset.sum_div]
  ring

/-- The normalized channel defined by the actual adjoint matrices. -/
noncomputable def adjointChannel (ρ : Matrix ColorIndex ColorIndex ℂ) :
    Matrix ColorIndex ColorIndex ℂ :=
  (1 / 3 : ℂ) • ∑ e : ColorIndex,
    AdjointColor.adjointMatrix e * ρ * AdjointColor.adjointMatrix e

/-- Hermiticity justifies writing the right factor as the adjoint. -/
theorem adjointChannel_eq_conjugation (ρ : Matrix ColorIndex ColorIndex ℂ) :
    adjointChannel ρ = (1 / 3 : ℂ) • ∑ e : ColorIndex,
      AdjointColor.adjointMatrix e * ρ * (AdjointColor.adjointMatrix e).conjTranspose := by
  simp only [AdjointColor.adjoint_hermitian_matrix, adjointChannel]

/-- Applying the real four-index kernel to an arbitrary complex matrix. -/
noncomputable def kernelAction (ρ : Matrix ColorIndex ColorIndex ℂ) :
    Matrix ColorIndex ColorIndex ℂ := fun a b =>
  ∑ c : ColorIndex, ∑ d : ColorIndex, (phiKernel a b c d : ℂ) * ρ c d

/-- The full adjoint-conjugation channel is exactly the action of the proved kernel. -/
theorem adjointChannel_eq_kernelAction (ρ : Matrix ColorIndex ColorIndex ℂ) :
    adjointChannel ρ = kernelAction ρ := by
  ext a b
  calc
    adjointChannel ρ a b =
        ∑ e : ColorIndex, ∑ c : ColorIndex, ∑ d : ColorIndex,
          (AdjointColor.adjointMatrix e a c * AdjointColor.adjointMatrix e d b / 3) *
            ρ c d := by
      simp only [adjointChannel, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply,
        Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e he
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro c hc
      apply Finset.sum_congr rfl
      intro d hd
      ring
    _ = ∑ c : ColorIndex, ∑ d : ColorIndex,
        (∑ e : ColorIndex,
          AdjointColor.adjointMatrix e a c * AdjointColor.adjointMatrix e d b / 3) *
            ρ c d := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro c hc
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro d hd
      rw [Finset.sum_mul]
    _ = kernelAction ρ a b := by
      simp only [← Finset.sum_div, adjoint_kernel, kernelAction]

/-- The actual adjoint Casimir gives exact unitality at this normalization. -/
theorem adjointChannel_one :
    adjointChannel (1 : Matrix ColorIndex ColorIndex ℂ) = 1 := by
  simp only [adjointChannel, mul_one, AdjointColor.adjoint_casimir_matrix, smul_smul]
  norm_num

/-- Cyclicity of trace and the actual adjoint Casimir prove trace preservation. -/
theorem adjointChannel_trace (ρ : Matrix ColorIndex ColorIndex ℂ) :
    Matrix.trace (adjointChannel ρ) = Matrix.trace ρ := by
  calc
    Matrix.trace (adjointChannel ρ) = (1 / 3 : ℂ) *
        ∑ e : ColorIndex, Matrix.trace
          (AdjointColor.adjointMatrix e * AdjointColor.adjointMatrix e * ρ) := by
      simp only [adjointChannel, Matrix.trace_smul, smul_eq_mul, Matrix.trace_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro e he
      exact Matrix.trace_mul_cycle _ _ _
    _ = (1 / 3 : ℂ) * Matrix.trace
        ((∑ e : ColorIndex, AdjointColor.adjointMatrix e * AdjointColor.adjointMatrix e) * ρ) := by
      rw [Finset.sum_mul, Matrix.trace_sum]
    _ = Matrix.trace ρ := by
      rw [AdjointColor.adjoint_casimir_matrix, Matrix.smul_mul, one_mul, Matrix.trace_smul]
      norm_num [smul_eq_mul]
      ring

#print axioms phiKernel_eq_X
#print axioms X_spectral_scaled
#print axioms phiMatrix_decomposition
#print axioms projectorMatrix_mul
#print axioms phiMatrix_eigenaction
#print axioms phiMatrix_power
#print axioms phiMatrix_power_succ
#print axioms phiTensor_power
#print axioms adjoint_kernel
#print axioms adjointChannel_eq_conjugation
#print axioms adjointChannel_eq_kernelAction
#print axioms adjointChannel_one
#print axioms adjointChannel_trace

end Color.Depolarization
