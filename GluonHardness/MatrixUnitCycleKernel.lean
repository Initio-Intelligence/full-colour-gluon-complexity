import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Tactic

/-! Color conservation of each permutation term of a matrix-unit kernel. -/
noncomputable section
namespace MatrixUnitCycleKernel
open Finset Equiv Matrix
variable {ι κ K : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ] [Field K]

def count (a : ι → κ) (c : κ) : ℕ := ∑ i, if a i=c then 1 else 0

def masked (a b : ι → κ) (w : Matrix ι ι K) : Matrix ι ι K :=
  fun i j => if b i=a j then w i j else 0

def regulated (a b : ι → κ) (z : ι → K) (d : K) : Matrix ι ι K :=
  masked a b (fun i j => (z i-z j-d)⁻¹)

def hamiltonian (A : Matrix ι ι K) : K := by
  classical
  exact ∑ p : Perm ι, if p.IsCycleOn Set.univ then ∏ i,A i (p i) else 0

theorem matching_counts (a b : ι → κ) (p : Perm ι) (h : ∀ i,b i=a (p i)) (c : κ) :
    count b c=count a c := by
  unfold count
  simp only [h]
  exact Equiv.sum_comp p (fun j => if a j=c then (1:ℕ) else 0)

theorem no_matching (a b : ι → κ) {c : κ} (h : count b c≠count a c) (p : Perm ι) :
    ∃ i,b i≠a (p i) := by
  by_contra! contra
  exact h (matching_counts a b p contra c)

theorem unbalanced_cycle (a b : ι → κ) {c : κ} (h : count b c≠count a c) (w : Matrix ι ι K) :
    hamiltonian (masked a b w)=0 := by
  classical
  apply sum_eq_zero
  intro p _
  obtain ⟨i,hi⟩ := no_matching a b h p
  split
  · exact prod_eq_zero (mem_univ i) (by simp [masked,hi])
  · rfl

private theorem vanishes (a b : ι → κ) {c : κ} (h : count b c≠count a c)
    (w : Matrix ι ι K) (p : Perm ι) : ∏ i,masked a b w (p i) i=0 := by
  obtain ⟨j,hj⟩ := no_matching a b h p.symm
  exact prod_eq_zero (mem_univ (p.symm j)) (by simp [masked,hj])

theorem unbalanced_block (a b : ι → κ) {c : κ} (h : count b c≠count a c) (w : Matrix ι ι K) :
    (masked a b w).permanent=0 ∧ Matrix.det (Matrix.of (fun i j => (masked a b w i j)^2))=0 := by
  constructor
  · exact sum_eq_zero (fun p _ => vanishes a b h w p)
  · rw [Matrix.det_apply (Matrix.of (fun i j => (masked a b w i j)^2))]
    apply sum_eq_zero
    intro p _
    simp only [Matrix.of_apply,Finset.prod_pow,vanishes a b h w p,zero_pow (by decide : 2≠0),smul_zero]

end MatrixUnitCycleKernel
