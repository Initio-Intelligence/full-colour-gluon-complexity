import GluonHardness.OrthogonalSpectralEnergy
import Mathlib.Analysis.Matrix.PosDef

noncomputable section
namespace MatrixSchattenBounds
open Matrix Finset OrthogonalSpectralEnergy
open scoped Matrix MatrixOrder ComplexOrder
variable {I : Type*} [Fintype I] [DecidableEq I]

def hsSq (A : Mat I) : ℝ := ∑ j,∑ i,Complex.normSq (A i j)
def hsNorm (A : Mat I) := Real.sqrt (hsSq A)
def singular (A : Mat I) (i : I) := Real.sqrt ((posSemidef_conjTranspose_mul_self A).1.eigenvalues i)
def traceNorm (A : Mat I) := ∑ i,singular A i

theorem hsSq_nonneg (A : Mat I) : 0≤hsSq A :=
  sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => Complex.normSq_nonneg _))

theorem trace_square (A : Mat I) : (A.conjTranspose*A).trace=(hsSq A:ℂ) := by
  simp only [hsSq,Complex.ofReal_sum,Matrix.trace,diag_apply,mul_apply,conjTranspose_apply]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  simp [Complex.star_def,Complex.normSq_apply,Complex.ext_iff,Complex.mul_re,Complex.mul_im]
  ring

theorem singular_energy (A : Mat I) : ∑ i,singular A i^2=hsSq A := by
  have h := congrArg Complex.re ((posSemidef_conjTranspose_mul_self A).1.trace_eq_sum_eigenvalues)
  rw [trace_square] at h
  simp only [Complex.ofReal_re,Complex.re_sum] at h
  simpa [singular,Real.sq_sqrt,eigenvalues_conjTranspose_mul_self_nonneg] using h.symm

theorem trace_le_hs (A : Mat I) : traceNorm A≤Real.sqrt (Fintype.card I)*hsNorm A := by
  have h := sum_mul_sq_le_sq_mul_sq (R:=ℝ) univ (fun _ : I => (1:ℝ)) (singular A)
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one,singular_energy] at h
  change (traceNorm A)^2≤(Fintype.card I:ℝ)*hsSq A at h
  have hc := Real.sq_sqrt (show 0≤(Fintype.card I:ℝ) by positivity)
  have hA := Real.sq_sqrt (hsSq_nonneg A)
  unfold hsNorm
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,hc,hA]
  exact h

theorem hermitian_energy (A : Mat I) (hA : A.IsHermitian) : hsSq A=∑ i,(hA.eigenvalues i)^2 := by
  let D : Mat I := Matrix.diagonal (fun i => (hA.eigenvalues i:ℂ))
  let U := Unitary.conjStarAlgAut ℂ _ hA.eigenvectorUnitary
  have hU : A=U D := hA.spectral_theorem
  have hsq : (A*A).trace=∑ i,(hA.eigenvalues i:ℂ)^2 := by
    calc
      (A*A).trace=(U (D*D)).trace := by rw [map_mul,←hU]
      _=(D*D).trace := by
        simp only [U,Unitary.conjStarAlgAut_apply,Matrix.trace_mul_cycle,Unitary.coe_star_mul_self,one_mul]
      _=_ := by simp [D,Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal,pow_two]
  have h := congrArg Complex.re (trace_square A)
  rw [hA.eq,hsq] at h
  simpa only [Complex.re_sum,←Complex.ofReal_pow,Complex.ofReal_re] using h.symm

theorem density_energy (A : Mat I) (hA : A.PosSemidef) (ht : A.trace=1) : hsSq A≤1 := by
  rw [hermitian_energy A hA.1]
  have h := congrArg Complex.re (hA.1.trace_eq_sum_eigenvalues)
  rw [ht] at h
  have hs : ∑ i,hA.1.eigenvalues i=1 := by
    simpa [Complex.re_sum] using h.symm
  have he := sum_sq_le_sq_sum_of_nonneg (s:=univ) (fun i _ => hA.eigenvalues_nonneg i)
  rwa [hs,one_pow] at he

end MatrixSchattenBounds
