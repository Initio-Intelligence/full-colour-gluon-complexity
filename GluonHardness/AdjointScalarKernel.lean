import GluonHardness.DepolarizationMixing

/-! A direct Schur argument for the concrete SU(3) adjoint. The color kernel
of any two covariant daughter tensors is scalar, at fixed parent spin labels. -/
noncomputable section
namespace Color.AdjointScalarKernel
open AdjointColor Depolarization DepolarizationMixing GadgetPowers
open scoped Matrix BigOperators

theorem singlet_polynomial : 6 • phiMatrix^3 =
    phiMatrix^2 + phiMatrix + 4 • projectorMatrix 0 := by
  rw [phiMatrix_power 3, phiMatrix_power 2, phiMatrix_decomposition]
  ext i j
  simp only [Fin.sum_univ_five, Matrix.smul_apply, Matrix.add_apply]
  norm_num [phiEigenvalue]
  ring

abbrev Local := Matrix ColorIndex ColorIndex ℂ
abbrev flatten (A : Local) : PairIndex → ℂ := fun x => A x.1 x.2
abbrev channelMatrix := Complex.ofRealHom.mapMatrix phiMatrix
abbrev singletMatrix := Complex.ofRealHom.mapMatrix (projectorMatrix 0)

theorem channel_flatten (A : Local) :
    channelMatrix *ᵥ flatten A = flatten (adjointChannel A) := by
  funext ⟨i,j⟩
  rw [adjointChannel_eq_kernelAction]
  simp [channelMatrix, flatten, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    phiMatrix, tensorMatrix, kernelAction]

theorem singlet_flatten (A : Local) :
    singletMatrix *ᵥ flatten A = flatten ((Matrix.trace A / 8) • (1 : Local)) := by
  funext ⟨i,j⟩
  simp only [singletMatrix, flatten, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    RingHom.mapMatrix_apply, Matrix.map_apply, singlet_entry,
    Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  by_cases h : i=j
  · subst j
    simp [Matrix.trace, apply_ite ((↑) : ℝ → ℂ), ite_mul, ← Finset.mul_sum, div_eq_inv_mul]
  · simp [h]

theorem fixed_scalar {A : Local} (h : adjointChannel A = A) :
    A = (Matrix.trace A / 8) • (1 : Local) := by
  have hv : channelMatrix *ᵥ flatten A = flatten A := (channel_flatten A).trans (congrArg flatten h)
  have hp (k : ℕ) : channelMatrix^k *ᵥ flatten A = flatten A := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← Matrix.mulVec_mulVec, hv, ih]
  have hc := congrArg (Complex.ofRealHom.mapMatrix) singlet_polynomial
  change _ = _ at hc
  simp only [map_nsmul, map_pow, map_add] at hc
  have hm := congrArg (fun M : Matrix PairIndex PairIndex ℂ => M *ᵥ flatten A) hc
  change (6 • channelMatrix^3) *ᵥ flatten A =
    (channelMatrix^2 + channelMatrix + 4 • singletMatrix) *ᵥ flatten A at hm
  rw [Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    hp, hp, hv, singlet_flatten] at hm
  ext i j
  have he := congrFun hm (i,j)
  change 6 • A i j = A i j + A i j + 4 • ((Matrix.trace A / 8) • (1 : Local)) i j at he
  norm_num only [nsmul_eq_mul, Nat.cast_ofNat] at he
  linear_combination he / 4

theorem adjoint_commutant {A : Local} (h : ∀ e, adjointMatrix e * A = A * adjointMatrix e) :
    A = (Matrix.trace A / 8) • (1 : Local) := by
  apply fixed_scalar
  simp only [adjointChannel, h, Matrix.mul_assoc, ← Matrix.mul_sum,
    adjoint_casimir_matrix, Matrix.mul_smul, Matrix.mul_one, smul_smul]
  norm_num

/-- The daughter index can encode all daughter colors and helicities. Use the
same daughter charges for either parent spin label. The resulting cross Gram
matrix can have different scalar values for different spin pairs. -/
theorem inclusive_covariant_kernel {D : Type*} [Fintype D] (U V : Matrix D ColorIndex ℂ)
    (T : ColorIndex → Matrix D D ℂ) (herm : ∀ e, (T e).conjTranspose = T e)
    (hU : ∀ e, T e * U = U * adjointMatrix e) (hV : ∀ e, T e * V = V * adjointMatrix e) :
    U.conjTranspose * V = (Matrix.trace (U.conjTranspose * V) / 8) • (1 : Local) := by
  apply adjoint_commutant
  intro e
  have hh := congrArg Matrix.conjTranspose (hU e)
  simp only [Matrix.conjTranspose_mul, herm, adjoint_hermitian_matrix] at hh
  rw [← Matrix.mul_assoc, ← hh, Matrix.mul_assoc, hV, Matrix.mul_assoc]

#print axioms singlet_polynomial
#print axioms fixed_scalar
#print axioms adjoint_commutant
#print axioms inclusive_covariant_kernel
end Color.AdjointScalarKernel
