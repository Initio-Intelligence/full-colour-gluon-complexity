import GluonHardness.FundamentalBridge
import GluonHardness.ColorProjectionBound
import GluonHardness.TreeComplexAmplitude
import Mathlib.Data.Matrix.Basis

/-! The trace pairing gives the external adjoint colors of a complex
three-by-three source. Its identity component decouples from the tree. -/
noncomputable section
namespace Color.PhysicalMatrixUnitProjection
open Matrix FundamentalGenerators FourGluonSeed ColorProjectionBound TreeComplexAmplitude
abbrev Mat := Matrix (Fin 3) (Fin 3) ℂ

def project (X : Mat) := X-(X.trace/3) • (1:Mat)
def matrixUnit (i j : Fin 3) : Mat := Matrix.single i j 1

theorem project_trace (X : Mat) : (project X).trace=0 := by
  simp [project,trace_sub,trace_smul,smul_eq_mul]

theorem project_unit (i j : Fin 3) :
    project (matrixUnit i j)=matrixUnit i j-((if i=j then 1 else 0 : ℂ)/3) • (1:Mat) := by
  by_cases h : i=j
  · subst j; simp [project,matrixUnit]
  · simp [project,matrixUnit,trace_single_eq_of_ne _ _ _ h,h]

theorem projection_spans (X : Mat) (h : X.trace=0) :
    X=∑ i,∑ j,X i j • project (matrixUnit i j) := by
  have h₁ : (∑ i,∑ j,X i j • matrixUnit i j)=X := by
    simpa [matrixUnit,Matrix.smul_single,smul_eq_mul] using (matrix_eq_sum_single X).symm
  have h₂ : (∑ i,∑ j,(X i j *((if i=j then 1 else 0:ℂ)/3)) • (1:Mat))=0 := by
    simp only [←Finset.sum_smul]
    have he : (∑ i, ∑ j,X i j *((if i=j then 1 else 0:ℂ)/3))=X.trace/3 := by
      simp [Matrix.trace,Matrix.diag,div_eq_mul_inv,Finset.sum_mul,ite_mul,mul_ite]
    rw [he,h]; simp
  simp_rw [project_unit,smul_sub,smul_smul,Finset.sum_sub_distrib,h₁,h₂,sub_zero]

def generator (a : ColorIndex) : Mat := Matrix.of (fundamentalMatrix a)

def adjoint (X : Mat) (a : ColorIndex) : ℂ := 2*(X*(generator a)).trace

theorem adjoint_generator (a b : ColorIndex) :
    adjoint (generator a) b = if a=b then 1 else 0 := by
  have h := fundamental_trace_pair a b
  unfold adjoint
  change 2*(∑ i,∑ j,fundamentalMatrix a i j*fundamentalMatrix b j i)=_
  rw [h]; split_ifs <;> norm_num

theorem adjoint_identity (a : ColorIndex) : adjoint 1 a=0 := by
  simp only [adjoint,one_mul]
  rw [show (generator a).trace=0 from fundamental_traceless a,mul_zero]

theorem adjoint_project (X : Mat) : adjoint (project X)=adjoint X := by
  funext a
  simp only [project,adjoint,sub_mul,Matrix.smul_mul,Matrix.one_mul,trace_sub,trace_smul,
    show (generator a).trace=0 from fundamental_traceless a,smul_zero,sub_zero]

def sourceAmplitude {n : ℕ} (X : Fin n → Mat) (p : Fin n → R4) (w : Fin n → C4) (r : Fin n) :=
  contract (fun i => adjoint (X i)) (fun c => complexAmplitude p w c r)

theorem identity_decouples {n : ℕ} (X : Fin n → Mat) (p : Fin n → R4) (w : Fin n → C4)
    (r i : Fin n) (h : X i=1) : sourceAmplitude X p w r=0 := by
  unfold sourceAmplitude contract
  apply Finset.sum_eq_zero
  intro c _
  have ht : tensor (fun j => adjoint (X j)) c=0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (by change adjoint (X i) (c i)=0; rw [h,adjoint_identity])
  rw [ht,zero_mul]

theorem units_agree {n : ℕ} (a b : Fin n → Fin 3) (p : Fin n → R4) (w : Fin n → C4) (r : Fin n) :
    sourceAmplitude (fun i => project (matrixUnit (a i) (b i))) p w r =
      sourceAmplitude (fun i => matrixUnit (a i) (b i)) p w r := by
  simp [sourceAmplitude,adjoint_project]

end Color.PhysicalMatrixUnitProjection
