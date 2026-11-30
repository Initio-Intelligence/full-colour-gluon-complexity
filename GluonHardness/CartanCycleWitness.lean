import GluonHardness.FourSourceDeterminant
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! The actual four distinct rational patch coordinates and traceless Cartan
color direction used to test two substitutions in the determinant formula. -/
noncomputable section
namespace CartanCycleWitness
open scoped BigOperators Kronecker
open Matrix SourceCycleCoefficient
abbrev Leg := Fin 4
abbrev Color := Fin 3

def z (i : Leg) : ℚ := i.val
def K : Matrix Leg Leg ℚ := fun i j => (z i-z j)⁻¹
def H : Matrix Color Color ℚ := diagonal ![1,-1,0]
def B : Matrix (Leg×Color) (Leg×Color) ℚ := (K : Matrix Leg Leg ℚ) ⊗ₖ H

theorem H_traceless : H.trace=0 := by norm_num [H,trace,Fin.sum_univ_three]
theorem K_skew : (K : Matrix Leg Leg ℚ).transpose = -K := by
  ext i j
  change (z j-z i)⁻¹ = -(z i-z j)⁻¹
  rw [←inv_neg]; congr 1; ring

private theorem kron_pow {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m m ℚ) (D : Matrix n n ℚ) (k : ℕ) :
    (A⊗ₖD)^k= (A^k) ⊗ₖ (D^k) := by
  induction k with
  | zero => simp [one_kronecker_one]
  | succ k ih => rw [pow_succ,pow_succ,pow_succ,ih,mul_kronecker_mul]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
theorem trace_K_four : ((K : Matrix Leg Leg ℚ)^4).trace=6929/324 := by
  norm_num [pow_succ,K,z,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_four,Matrix.one_apply]

theorem trace_H_four : (H^4).trace=2 := by
  norm_num [H,Matrix.diagonal_pow,Matrix.trace,Fin.sum_univ_three]

theorem univariate_wrong_value :
    PowerSeries.coeff 4 (PowerSeries.logOf (FormalLogDet.pencil B).det) = -6929/648 := by
  rw [FormalLogDet.coefficient B 3,B,kron_pow,trace_kronecker,trace_K_four,trace_H_four]
  norm_num

set_option maxHeartbeats 2000000 in
theorem cycle_zero : colorCycle (fun _ : Leg => H) z 3 0=0 := by
  let term (l : List Leg) : ℚ := if ∀ j, ((0:Leg)::l).count j=1 then
    ((List.replicate (l.length+1) H).prod).trace / edgeProduct z 0 0 l else 0
  have h : colorCycle (fun _ : Leg => H) z 3 0 = ∑ w : Fin 3 → Leg, term (List.ofFn w) := by
    unfold colorCycle term
    simp
  rw [h,sum_triple]
  norm_num [Fin.sum_univ_four,term, List.prod_replicate, trace_H_four,
    Fin.forall_fin_succ,List.count_cons,edgeProduct,z]

private theorem trace_H_two : (H*H).trace=2 := by
  norm_num [H,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_three]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem determinant_wrong_value :
    FourSourceDeterminant.squarefreeDet (fun _ : Leg => H) z = 169/36 := by
  refine (FourSourceDeterminant.determinant_squarefree (fun _ : Leg => H) z).trans ?_
  rw [cycle_zero]
  norm_num [FourSourceDeterminant.pair,trace_H_two,z]

end CartanCycleWitness
