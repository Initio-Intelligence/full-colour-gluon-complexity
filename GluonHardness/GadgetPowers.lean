import GluonHardness.RealBridge
import GluonHardness.ColorSpectrum
import GluonHardness.TensorNetwork
import Mathlib.Data.Matrix.Basic

/-!
# Matrix powers and the finite four-index tensor adapter

The generic power theorem requires only completeness and left eigenaction,
not orthogonality. The tensor adapter proves that the concrete double-index
contraction is ordinary multiplication of 64-by-64 matrices.
-/

namespace Color.GadgetPowers

/-- Completeness and left eigenaction suffice for every nonnegative power. -/
theorem matrix_power_of_eigenaction {n J R : Type*} [Fintype n] [DecidableEq n]
    [Fintype J] [CommSemiring R] (Y : Matrix n n R) (P : J → Matrix n n R)
    (w : J → R) (hs : ∑ j, P j = 1) (ha : ∀ j, Y * P j = w j • P j) (k : ℕ) :
    Y ^ k = ∑ j, w j ^ k • P j := by
  induction k with
  | zero => simpa using hs.symm
  | succ k ih =>
    rw [pow_succ', ih, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Matrix.mul_smul, ha, smul_smul, pow_succ]

abbrev PairIndex := Fin 8 × Fin 8

/-- Pair the first two and last two indices into matrix row and column indices. -/
def tensorMatrix {R : Type*} (A : Fin 8 → Fin 8 → Fin 8 → Fin 8 → R) :
    Matrix PairIndex PairIndex R := fun i j => A i.1 i.2 j.1 j.2

def matrixTensor {R : Type*} (A : Matrix PairIndex PairIndex R) :
    Fin 8 → Fin 8 → Fin 8 → Fin 8 → R := fun a b c d => A (a, b) (c, d)

@[simp] theorem matrixTensor_tensorMatrix {R : Type*}
    (A : Fin 8 → Fin 8 → Fin 8 → Fin 8 → R) :
    matrixTensor (tensorMatrix A) = A := rfl

@[simp] theorem tensorMatrix_matrixTensor {R : Type*}
    (A : Matrix PairIndex PairIndex R) : tensorMatrix (matrixTensor A) = A := rfl

theorem tensorMatrix_injective {R : Type*} :
    Function.Injective (tensorMatrix (R := R)) := by
  intro A B h
  funext a b c d
  exact congrFun (congrFun h (a, b)) (c, d)

/-- Real tensor composition is exactly matrix multiplication. -/
theorem tensorMatrix_realCompose (A B : RealTensor4) :
    tensorMatrix (realCompose A B) = tensorMatrix A * tensorMatrix B := by
  ext i j
  simp [tensorMatrix, realCompose, Matrix.mul_apply, Fintype.sum_prod_type]

@[simp] theorem tensorMatrix_interpret_compose (A B : Tensor4) :
    tensorMatrix (interpretTensor (compose A B)) =
      tensorMatrix (interpretTensor A) * tensorMatrix (interpretTensor B) := by
  rw [interpret_compose, tensorMatrix_realCompose]

@[simp] theorem tensorMatrix_interpret_add (A B : Tensor4) :
    tensorMatrix (interpretTensor (tensorAdd A B)) =
      tensorMatrix (interpretTensor A) + tensorMatrix (interpretTensor B) := by
  ext i j
  simp [tensorMatrix, interpretTensor, tensorAdd, interpret_add]

@[simp] theorem tensorMatrix_interpret_scale (n : ℤ) (A : Tensor4) :
    tensorMatrix (interpretTensor (tensorScale n A)) =
      (n : ℝ) • tensorMatrix (interpretTensor A) := by
  ext i j
  simp [tensorMatrix, interpretTensor, tensorScale, interpret_scale]

@[simp] theorem tensorMatrix_interpret_identity :
    tensorMatrix (interpretTensor identity) = (1 : Matrix PairIndex PairIndex ℝ) := by
  ext i j
  by_cases hij : i.1 = j.1 ∧ i.2 = j.2 <;>
    simp [tensorMatrix, interpretTensor, identity, interpret, Matrix.one_apply,
      Prod.ext_iff, hij]

/-- A chain is defined by actual tensor composition, with the identity at length zero. -/
noncomputable def realTensorPower (A : RealTensor4) : ℕ → RealTensor4
  | 0 => interpretTensor identity
  | k + 1 => realCompose A (realTensorPower A k)

theorem tensorMatrix_realTensorPower (A : RealTensor4) (k : ℕ) :
    tensorMatrix (realTensorPower A k) = tensorMatrix A ^ k := by
  induction k with
  | zero => simp [realTensorPower]
  | succ k ih =>
    rw [realTensorPower, tensorMatrix_realCompose, ih, pow_succ']

/-- A matrix spectral sum transports to the same pointwise local-tensor sum. -/
theorem matrixTensor_sum_smul {R : Type*} [CommSemiring R]
    (P : Fin 5 → Matrix PairIndex PairIndex R) (w : Fin 5 → R) :
    TensorNetwork.ofCurried (matrixTensor (∑ j, w j • P j)) =
      TensorNetwork.mixture w (fun j => TensorNetwork.ofCurried (matrixTensor (P j))) := by
  funext a
  simp [TensorNetwork.ofCurried, matrixTensor, TensorNetwork.mixture,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

/-- Conditional tensor-chain version of the generic matrix theorem. -/
theorem tensor_power_of_eigenaction (A : RealTensor4) (P : Fin 5 → RealTensor4)
    (w : Fin 5 → ℝ) (hs : ∑ j, tensorMatrix (P j) = 1)
    (ha : ∀ j, tensorMatrix A * tensorMatrix (P j) = w j • tensorMatrix (P j))
    (k : ℕ) :
    TensorNetwork.ofCurried (realTensorPower A k) =
      TensorNetwork.mixture (fun j => w j ^ k) (fun j => TensorNetwork.ofCurried (P j)) := by
  have hp := matrix_power_of_eigenaction (tensorMatrix A)
    (fun j => tensorMatrix (P j)) w hs ha k
  have ht : realTensorPower A k =
      matrixTensor (∑ j, w j ^ k • tensorMatrix (P j)) := by
    apply tensorMatrix_injective
    rw [tensorMatrix_realTensorPower, hp, tensorMatrix_matrixTensor]
  rw [ht]
  simpa only [matrixTensor_tensorMatrix] using
    matrixTensor_sum_smul (fun j => tensorMatrix (P j)) (fun j => w j ^ k)

/-- The actual six-vertex gadget, interpreted as a real matrix. -/
noncomputable def gadgetMatrix : Matrix PairIndex PairIndex ℝ :=
  tensorMatrix (interpretTensor Y)

/-- Normalize the checked integer-pair tensors `Q_j = 120 P_j`. -/
noncomputable def projectorMatrix (j : Fin 5) : Matrix PairIndex PairIndex ℝ :=
  (120 : ℝ)⁻¹ • tensorMatrix (interpretTensor (scaledProjector j))

noncomputable def normalizedProjector (j : Fin 5) : RealTensor4 :=
  matrixTensor (projectorMatrix j)

noncomputable def localProjectors : Fin 5 → TensorNetwork.LocalTensor ℝ :=
  fun j => TensorNetwork.ofCurried (normalizedProjector j)

/-- The checked eigenvalue labels are the same five actual natural bases. -/
theorem eigenvalue_real_eq (j : Fin 5) :
    (eigenvalue j : ℝ) = (Histogram.eigenvalueNat j : ℝ) := by
  fin_cases j <;> norm_num [eigenvalue, Histogram.eigenvalueNat]

theorem scaledProjectorMatrices_sum :
    (∑ j : Fin 5, tensorMatrix (interpretTensor (scaledProjector j))) =
      (120 : ℝ) • (1 : Matrix PairIndex PairIndex ℝ) := by
  have hs := congrArg (fun A : Tensor4 => tensorMatrix (interpretTensor A))
    scaled_projectors_sum
  simp only [tensorMatrix_interpret_add, tensorMatrix_interpret_scale,
    tensorMatrix_interpret_identity] at hs
  simpa [Fin.sum_univ_five, scaledProjector, add_assoc] using hs

/-- Completeness of the normalized concrete projector matrices. -/
theorem projectorMatrix_sum : (∑ j : Fin 5, projectorMatrix j) = 1 := by
  unfold projectorMatrix
  rw [← Finset.smul_sum, scaledProjectorMatrices_sum, smul_smul]
  norm_num

/-- Concrete eigenaction, transported from the exact finite certificate. -/
theorem projectorMatrix_eigenaction (j : Fin 5) :
    gadgetMatrix * projectorMatrix j =
      (Histogram.eigenvalueNat j : ℝ) • projectorMatrix j := by
  have hq := congrArg (fun A : Tensor4 => tensorMatrix (interpretTensor A))
    (gadget_eigenaction j)
  simp only [tensorMatrix_interpret_compose, tensorMatrix_interpret_scale] at hq
  unfold gadgetMatrix projectorMatrix
  rw [Matrix.mul_smul, hq, eigenvalue_real_eq, smul_smul, smul_smul, mul_comm]

/-- No spectral hypotheses remain: every power of the actual gadget has the
claimed five-term spectral expansion. -/
theorem gadgetMatrix_power (k : ℕ) :
    gadgetMatrix ^ k =
      ∑ j : Fin 5, (Histogram.eigenvalueNat j : ℝ) ^ k • projectorMatrix j :=
  matrix_power_of_eigenaction gadgetMatrix projectorMatrix
    (fun j => (Histogram.eigenvalueNat j : ℝ))
    projectorMatrix_sum projectorMatrix_eigenaction k

/-- The tensor obtained by composing `k` actual gadgets equals the local
spectral tensor used in the network expansion. -/
theorem gadget_power_spectralTensor (k : ℕ) :
    TensorNetwork.ofCurried (realTensorPower (interpretTensor Y) k) =
      TensorNetwork.spectralTensor localProjectors k := by
  have hs : (∑ j : Fin 5, tensorMatrix (normalizedProjector j)) = 1 := by
    simpa only [normalizedProjector, tensorMatrix_matrixTensor] using projectorMatrix_sum
  have ha : ∀ j : Fin 5,
      tensorMatrix (interpretTensor Y) * tensorMatrix (normalizedProjector j) =
        (Histogram.eigenvalueNat j : ℝ) • tensorMatrix (normalizedProjector j) := by
    intro j
    simpa only [normalizedProjector, tensorMatrix_matrixTensor, gadgetMatrix] using
      projectorMatrix_eigenaction j
  change TensorNetwork.ofCurried (realTensorPower (interpretTensor Y) k) =
    TensorNetwork.mixture (fun j => (Histogram.eigenvalueNat j : ℝ)^k)
      (fun j => TensorNetwork.ofCurried (normalizedProjector j))
  exact tensor_power_of_eigenaction (interpretTensor Y) normalizedProjector
    (fun j => (Histogram.eigenvalueNat j : ℝ)) hs ha k

/-- Concrete gadget-chain network expansion, with no assumed spectral or
network-expansion equation. Coefficients are fixed independently of `k`. -/
theorem gadget_chain_network_expansion {m e : ℕ} (N : TensorNetwork m e) (k : ℕ) :
    N.evaluate (TensorNetwork.ofCurried (realTensorPower (interpretTensor Y) k)) =
      ∑ h : Histogram.FixedTotal m,
        N.histogramCoefficient localProjectors h * (h.val.product : ℝ) ^ k := by
  rw [gadget_power_spectralTensor]
  exact N.evaluate_spectralTensor localProjectors k

#print axioms matrix_power_of_eigenaction
#print axioms tensorMatrix_realCompose
#print axioms tensorMatrix_realTensorPower
#print axioms tensor_power_of_eigenaction
#print axioms projectorMatrix_sum
#print axioms projectorMatrix_eigenaction
#print axioms gadgetMatrix_power
#print axioms gadget_power_spectralTensor
#print axioms gadget_chain_network_expansion

end Color.GadgetPowers
