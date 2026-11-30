import GluonHardness.AdjointColor

/-! The precision proof uses generators of trace norm one. Rescale the
project's fundamental generators and the corresponding adjoint matrices. -/
noncomputable section
namespace Color.ProjectedColorChain
open AdjointColor
open scoped BigOperators Matrix

def rootTwo : ℂ := (Real.sqrt 2 : ℝ)

theorem rootTwo_sq : rootTwo^2 = 2 := by
  unfold rootTwo
  exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)

theorem rootTwo_ne_zero : rootTwo ≠ 0 := by
  intro h
  have := rootTwo_sq
  rw [h] at this
  norm_num at this

def traceGenerator (a : ColorIndex) (i j : Fin 3) : ℂ :=
  rootTwo * FundamentalGenerators.fundamentalMatrix a i j

theorem trace_normalization (a b : ColorIndex) :
    ∑ i : Fin 3, ∑ j : Fin 3, traceGenerator a i j * traceGenerator b j i =
      if a=b then 1 else 0 := by
  unfold traceGenerator
  simp_rw [show ∀ x y : ℂ, rootTwo*x*(rootTwo*y) = rootTwo^2*(x*y) by intros; ring,
    ← Finset.mul_sum]
  rw [rootTwo_sq, FundamentalGenerators.fundamental_trace_pair]
  split <;> norm_num

def generator (a : ColorIndex) : Matrix ColorIndex ColorIndex ℂ :=
  rootTwo • adjointMatrix a

def negative : ColorIndex → ℂ := fun i =>
  if i=0 then rootTwo⁻¹ else if i=1 then -Complex.I / rootTwo else 0

def positive : ColorIndex → ℂ := fun i => star (negative i)

private theorem first_column (i : ColorIndex) :
    G 2 i 0 = if i=1 then (-2,0) else (0,0) := by revert i; decide +kernel
private theorem second_column (i : ColorIndex) :
    G 2 i 1 = if i=0 then (2,0) else (0,0) := by revert i; decide +kernel

theorem embedded_eigenvector : (generator 2) *ᵥ negative = (-rootTwo) • negative := by
  funext i
  simp only [generator, Matrix.mulVec, dotProduct, negative, Matrix.smul_apply,
    Pi.smul_apply, smul_eq_mul, mul_ite, mul_zero]
  simp [Fin.sum_univ_eight, adjointMatrix_eq, first_column, second_column,
    interpret, negative]
  split_ifs <;> simp_all [rootTwo_ne_zero, Complex.I_sq] <;> ring_nf <;>
    simp [Complex.I_sq, rootTwo_ne_zero]

theorem dual_pair : positive ⬝ᵥ negative = 1 := by
  have hs : star rootTwo = rootTwo := by simp [rootTwo]
  simp [dotProduct, negative, positive, Fin.sum_univ_eight, hs, Complex.star_def,
    rootTwo, Complex.conj_I]
  have h : ((Real.sqrt 2 : ℝ) : ℂ)^2 = 2 := rootTwo_sq
  have hn : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := rootTwo_ne_zero
  field_simp
  norm_num [Complex.I_sq, h]

/-- With all internal colors fixed to the embedded Cartan direction, every
ordered chain of m internal legs gives the same endpoint contraction. -/
theorem chain (m : ℕ) : positive ⬝ᵥ ((generator 2)^m *ᵥ negative) = (-rootTwo)^m := by
  have aux (k : ℕ) : (generator 2)^k *ᵥ negative = (-rootTwo)^k • negative := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← Matrix.mulVec_mulVec, embedded_eigenvector, Matrix.mulVec_smul,
        ih, smul_smul, pow_succ, mul_comm (-rootTwo)]
  rw [aux, dotProduct_smul, dual_pair, smul_eq_mul, mul_one]

#print axioms embedded_eigenvector
#print axioms dual_pair
#print axioms trace_normalization
#print axioms chain
end Color.ProjectedColorChain
