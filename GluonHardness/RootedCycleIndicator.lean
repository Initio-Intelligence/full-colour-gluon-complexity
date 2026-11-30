import GluonHardness.DeterminantCollapse
import GluonHardness.MatrixUnitCycleKernel
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! Deleting the marked column of a permutation matrix detects whether
the marked cycle contains every point. This also detects other fixed points. -/
noncomputable section
namespace RootedCycleIndicator
open Matrix Finset Equiv ComplementaryPrincipalMinors
variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

def cut (p : Perm ι) (r : ι) : Matrix ι ι K :=
  Matrix.of (fun i j => if j≠r ∧ i=p j then 1 else 0)

theorem all_minors (A : Matrix ι ι K) :
    (1+A).det=∑ s : Finset ι,(block A s).det := by
  let D := (Matrix.detRowAlternating : (ι → K) [⋀^ι]→ₗ[K] K)
  calc
    _ = D ((fun i => A i)+(fun i => (1:Matrix ι ι K) i)) := by rw [add_comm]; rfl
    _ = _ := (D.map_add_univ _ _).trans (sum_congr rfl (fun s _ => patch_det A s))

theorem zero_at_root (p : Perm ι) (r : ι) (s : Finset ι) (hr : r∈s) :
    (block (-(cut p r : Matrix ι ι K)) s).det=0 := by
  apply Matrix.det_eq_zero_of_column_eq_zero ⟨r,hr⟩
  intro i; simp [block,cut]

private theorem leaves_set (p : Perm ι) (hc : p.IsCycleOn Set.univ)
    (r : ι) (s : Finset ι) (hr : r∉s) (hs : s.Nonempty) : ∃ j∈s,p j∉s := by
  by_contra! h
  obtain ⟨j,hj⟩ := hs
  obtain ⟨m,hm⟩ := (hc.2 (Set.mem_univ j) (Set.mem_univ r)).exists_nat_pow_eq
  have hp (k : ℕ) : (p^k) j ∈ s := by
    induction k with
    | zero => simpa
    | succ k ih => simpa [pow_succ',Perm.mul_apply] using h _ ih
  exact hr (hm ▸ hp m)

private theorem nonempty_zero (p : Perm ι) (hc : p.IsCycleOn Set.univ) (r : ι) (s : Finset ι)
    (hs : s.Nonempty) : (block (-(cut p r : Matrix ι ι K)) s).det=0 := by
  by_cases hr : r∈s
  · exact zero_at_root p r s hr
  obtain ⟨j,hj,hp⟩ := leaves_set p hc r s hr hs
  apply Matrix.det_eq_zero_of_column_eq_zero ⟨j,hj⟩
  intro i
  have hi : (i : ι)≠p j := fun he => hp (he ▸ i.property)
  simp [block,cut,hi]

open Classical in
theorem indicator (p : Perm ι) (r : ι) :
    (1-(cut p r : Matrix ι ι K)).det=(if p.IsCycleOn Set.univ then 1 else 0) := by
  classical
  by_cases hc : p.IsCycleOn Set.univ
  · rw [if_pos hc,sub_eq_add_neg,all_minors,Finset.sum_eq_single ∅]
    · simp [block]
    · intro s _ hn; exact nonempty_zero p hc r s (Finset.nonempty_iff_ne_empty.mpr hn)
    · simp
  · rw [if_neg hc]
    obtain ⟨j,hj⟩ : ∃ j,¬p.SameCycle r j := by
      by_contra! h
      exact hc ⟨p.bijOn (fun _ => Iff.rfl),fun i _ j _ => (h i).symm.trans (h j)⟩
    let w := fun i => if p.SameCycle r i then (0:K) else 1
    have hw : w≠0 := fun h => by simpa [w,hj] using congrFun h j
    apply Matrix.exists_vecMul_eq_zero_iff.mp
    refine ⟨w,hw,?_⟩
    rw [Matrix.vecMul_sub,Matrix.vecMul_one,sub_eq_zero]
    funext i
    by_cases hr : i=r
    · subst i; simp [Matrix.vecMul,dotProduct,cut,w,Perm.SameCycle.refl]
    · have step : w (p i)=w i := by simp [w]
      simp [Matrix.vecMul,dotProduct,cut,hr,step]

end RootedCycleIndicator
