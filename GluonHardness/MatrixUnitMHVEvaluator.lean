import GluonHardness.BalancedMatrixUnitKernel
import GluonHardness.HamiltonianDeterminantSelector
import GluonHardness.MatrixUnitTraceCycle
import GluonHardness.DensePivotDeterminant

/-! The matrix-unit cyclic trace evaluator uses scalar residue products,
two dense Gaussian eliminations per node, and direct Lagrange weights. -/
namespace MatrixUnitMHVEvaluator
open Finset Matrix MatrixUnitCycleKernel BalancedMatrixUnitKernel DeterminantCollapse
open ComplementaryPrincipalMinors CycleRegulatorPolynomial DensePivotDeterminant
variable {K : Type} [Field K] [DecidableEq K] {n q : ℕ}
abbrev Labels (n q : ℕ) := Fin n → Fin q

def sample (r : Fin n) (a b : Labels n q) (z : Fin n → K) (d : K) : K :=
  let A := regulated a b z d
  let l := FilteredCauchyFactors.left a b z (fun j => z j+d)
  let v := FilteredCauchyFactors.right a b z (fun j => z j+d)
  let scale := Vector.ofFn (fun i => l i*v i)
  let B := Matrix.of (fun i j => (if i=j ∧ i≠r then 1 else 0)-scale[i]*(A i j)^2)
  (-1:K)^n*(run n (pack A)).1*(run n (pack B)).1

theorem sample_eq (r : Fin n) (a b : Labels n q) (z : Fin n → K) (d : K)
    (hz : Function.Injective z) (hd : ∀ i j,z i-z j≠d) (h : balanced a b) :
    sample r a b z d=hamiltonian (regulated a b z d) := by
  obtain ⟨c,hl,hv⟩ := explicit_certificate a b z d hz hd h
  rw [HamiltonianDeterminantSelector.selector_eq, DeterminantCollapse.collapse r _ c.left c.right
    (isUnit_iff_ne_zero.mpr c.det_ne) c.inverse_eq (principal a b z d hz hd),hl,hv]
  simp only [sample,DensePivotDeterminant.correct,unpack_pack,Fintype.card_fin,Vector.getElem_ofFn]
  congr 2
  ext i j
  simp [except,Matrix.diagonal_mul,squared,Matrix.diagonal_apply]
  split_ifs <;> simp_all

def Qval (z : Fin n → K) (d : K) := ∏ e ∈ (univ : Finset (Fin n)).offDiag,(z e.1-z e.2-d)
def point (t : ℕ) : K := ((t+1:ℕ):K)
def interpolationWeight (s : Finset ℕ) (t : ℕ) : K :=
  ∏ j ∈ s.erase t,((point t : K)-point j)⁻¹*(-point j)

def evaluate (r : Fin n) (a b : Labels n q) (z : Fin n → K) : K :=
  if ∀ c,count b c=count a c then
    let s := nodes z
    (∑ t ∈ s,Qval z (point t)*sample r a b z (point t)*interpolationWeight s t)/Qval z 0
  else 0

theorem exact [Nontrivial (Fin n)] [CharZero K] (r : Fin n) (a b : Labels n q) (z : Fin n → K)
    (hz : Function.Injective z) : evaluate r a b z=MatrixUnitTraceCycle.traceSum a b z r := by
  classical
  rw [MatrixUnitTraceCycle.trace_eq_kernel]
  by_cases h : balanced a b
  · rw [interpolate_zero a b z hz]
    unfold evaluate
    unfold balanced at h
    rw [if_pos h]
    have hv (d : K) : (denominator z).eval d=Qval z d := by
      simp [denominator,Qval,factor,Polynomial.eval_prod]
    simp only [hv,Lagrange.interpolate_apply,Polynomial.eval_finsetSum,Polynomial.eval_mul,
      Polynomial.eval_C,Lagrange.basis,Polynomial.eval_prod,Lagrange.basisDivisor,
      Polynomial.eval_sub,Polynomial.eval_X,zero_sub]
    congr 1
    apply sum_congr rfl
    intro t ht
    rw [sample_eq r a b z (point t) hz (node_avoids z ht) h]
    rfl
  · obtain ⟨c,hc⟩ := not_forall.mp h
    exact (if_neg h).trans (unbalanced_cycle a b hc _).symm

end MatrixUnitMHVEvaluator
