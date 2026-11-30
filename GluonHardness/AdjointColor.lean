import GluonHardness.FundamentalBridge
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Explicit SU(3) adjoint matrices

All finite identities below are computed from the actual `Color.G` table.
The exact matrix A is twice the conventional adjoint generator T.
-/

namespace Color.AdjointColor
open FundamentalGenerators

/-- A_a = 2T_a = -i G_abc in the exact complex integer-pair arithmetic. -/
def adjointEntry (a i j : ColorIndex) : Entry := imagEntry (ZRoot3.neg (G a i j))

def matrixMul8 (A B : ColorIndex → ColorIndex → Entry) (i j : ColorIndex) : Entry :=
  FundamentalGenerators.sum8 (fun k => mul (A i k) (B k j))

def trace8 (A : ColorIndex → ColorIndex → Entry) : Entry :=
  FundamentalGenerators.sum8 (fun i => A i i)

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Exact Hermiticity of the scaled actual adjoint matrices. -/
theorem scaled_hermitian : ∀ a i j : ColorIndex,
    conjugate (adjointEntry a j i) = adjointEntry a i j := by
  decide +kernel

/-- Exact scaled adjoint Casimir, A=2T: sum_a A_a A_a=12 I. -/
theorem scaled_casimir : ∀ i j : ColorIndex,
    FundamentalGenerators.sum8 (fun a => matrixMul8 (adjointEntry a) (adjointEntry a) i j) =
      realEntry (if i = j then (12, 0) else (0, 0)) := by
  decide +kernel

/-- Exact scaled triple trace: Tr(A_a A_b A_c)=6i G_abc. -/
theorem scaled_triple_trace : ∀ a b c : ColorIndex,
    trace8 (matrixMul8 (matrixMul8 (adjointEntry a) (adjointEntry b)) (adjointEntry c)) =
      imagEntry (ZRoot3.scale 6 (G a b c)) := by
  decide +kernel

/-- The exact scaled entries interpreted as ordinary complex numbers. -/
noncomputable def scaledMatrix (a : ColorIndex) : Matrix ColorIndex ColorIndex ℂ :=
  fun i j => interpretEntry (adjointEntry a i j)

/-- The actual conventionally normalized adjoint generators. -/
noncomputable def adjointMatrix (a : ColorIndex) : Matrix ColorIndex ColorIndex ℂ :=
  fun i j => scaledMatrix a i j / 2

theorem scaledMatrix_eq (a i j : ColorIndex) :
    scaledMatrix a i j = -Complex.I * (interpret (G a i j) : ℂ) := by
  simp only [scaledMatrix, adjointEntry, interpretEntry_imag, interpret_neg, Complex.ofReal_neg]
  ring

theorem adjointMatrix_eq (a i j : ColorIndex) :
    adjointMatrix a i j = -Complex.I * (interpret (G a i j) : ℂ) / 2 := by
  rw [adjointMatrix, scaledMatrix_eq]

/-- Cyclic symmetry of the actual G table. -/
theorem G_cyclic : ∀ a b c : ColorIndex, G a b c = G b c a := by decide +kernel

/-- Antisymmetry of the actual G table in its last two slots. -/
theorem G_swap_last : ∀ a b c : ColorIndex, G a c b = ZRoot3.neg (G a b c) := by
  decide +kernel

theorem real_G_cyclic (a b c : ColorIndex) : interpret (G a b c) = interpret (G b c a) := by
  rw [G_cyclic]

theorem real_G_swap_last (a b c : ColorIndex) : interpret (G a c b) = -interpret (G a b c) := by
  rw [G_swap_last, interpret_neg]

/-- Actual adjoint generators are Hermitian. -/
theorem adjoint_hermitian (a i j : ColorIndex) :
    star (adjointMatrix a j i) = adjointMatrix a i j := by
  have h := congrArg interpretEntry (scaled_hermitian a i j)
  rw [interpretEntry_conjugate] at h
  simp only [adjointMatrix, scaledMatrix, star_div₀, h, star_ofNat]

theorem adjoint_hermitian_matrix (a : ColorIndex) :
    (adjointMatrix a).conjTranspose = adjointMatrix a := by
  ext i j
  exact adjoint_hermitian a i j

/-- Scaled Casimir transported from exact arithmetic to complex matrices. -/
theorem complex_scaled_casimir (i j : ColorIndex) :
    (∑ a : ColorIndex, ∑ k : ColorIndex, scaledMatrix a i k * scaledMatrix a k j) =
      if i = j then (12 : ℂ) else 0 := by
  have h := congrArg interpretEntry (scaled_casimir i j)
  simp only [interpretEntry_sum8, matrixMul8, interpretEntry_mul] at h
  change (∑ a : ColorIndex, ∑ k : ColorIndex,
    interpretEntry (adjointEntry a i k) * interpretEntry (adjointEntry a k j)) = _
  rw [h]
  split <;> simp_all [interpretEntry, realEntry, interpret, ZRoot3.zero]

/-- Standard adjoint Casimir C_A=3, entrywise. -/
theorem adjoint_casimir (i j : ColorIndex) :
    (∑ a : ColorIndex, ∑ k : ColorIndex, adjointMatrix a i k * adjointMatrix a k j) =
      if i = j then (3 : ℂ) else 0 := by
  unfold adjointMatrix
  simp only [div_mul_div_comm, ← Finset.sum_div]
  rw [complex_scaled_casimir]
  split <;> norm_num

/-- Standard adjoint Casimir as a genuine matrix identity. -/
theorem adjoint_casimir_matrix :
    (∑ a : ColorIndex, adjointMatrix a * adjointMatrix a) =
      (3 : ℂ) • (1 : Matrix ColorIndex ColorIndex ℂ) := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply, adjoint_casimir]
  split <;> simp

/-- Scaled triple trace transported to the ordinary complex field. -/
theorem complex_scaled_triple_trace (a b c : ColorIndex) :
    Matrix.trace (scaledMatrix a * scaledMatrix b * scaledMatrix c) =
      6 * Complex.I * (interpret (G a b c) : ℂ) := by
  have h := congrArg interpretEntry (scaled_triple_trace a b c)
  simp only [trace8, matrixMul8, interpretEntry_sum8, interpretEntry_mul,
    interpretEntry_imag, interpret_scale, Complex.ofReal_mul] at h
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, scaledMatrix]
  rw [h]
  norm_num
  ring

/-- Actual triple trace: Tr(T_a T_b T_c)=(3i/4)G_abc=(3i/2)f_abc. -/
theorem adjoint_triple_trace (a b c : ColorIndex) :
    Matrix.trace (adjointMatrix a * adjointMatrix b * adjointMatrix c) =
      (3 * Complex.I / 4) * (interpret (G a b c) : ℂ) := by
  have h := complex_scaled_triple_trace a b c
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply] at h ⊢
  unfold adjointMatrix
  simp only [div_mul_div_comm, ← Finset.sum_div]
  rw [h]
  ring

/-- Inversion of the triple trace, exposing the local f tensor as a trace word. -/
theorem f_eq_adjoint_triple_trace (a b c : ColorIndex) :
    (interpret (G a b c) : ℂ) / 2 =
      (-2 * Complex.I / 3) * Matrix.trace (adjointMatrix a * adjointMatrix b * adjointMatrix c) := by
  rw [adjoint_triple_trace]
  ring_nf
  simp only [Complex.I_sq]
  ring

end Color.AdjointColor

#print axioms Color.AdjointColor.scaled_hermitian
#print axioms Color.AdjointColor.scaled_casimir
#print axioms Color.AdjointColor.scaled_triple_trace
#print axioms Color.AdjointColor.adjointMatrix_eq

#print axioms Color.AdjointColor.G_cyclic
#print axioms Color.AdjointColor.G_swap_last
#print axioms Color.AdjointColor.adjoint_hermitian
#print axioms Color.AdjointColor.adjoint_casimir_matrix
#print axioms Color.AdjointColor.adjoint_triple_trace

#print axioms Color.AdjointColor.f_eq_adjoint_triple_trace
