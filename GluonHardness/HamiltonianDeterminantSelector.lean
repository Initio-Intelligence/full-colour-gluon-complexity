import GluonHardness.PermutationExtensionSum
import GluonHardness.RootedCycleIndicator

/-! The rooted determinant/permanent selector counts exactly the permutations
with a single orbit, with the orientation and empty-block conventions of HC. -/
noncomputable section
namespace HamiltonianDeterminantSelector
open Finset Matrix Equiv MatrixUnitCycleKernel RootedCycleIndicator PermutationExtensionSum
open DeterminantCollapse ComplementaryPrincipalMinors
variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

open Classical in
private theorem monomial (r : ι) (s : Finset ι) (hr : r∉s) (p : Perm ι) (q : Perm s) :
    (∏ i : s,block (cut p r : Matrix ι ι K) s (q i) i)= if Extends s q p then 1 else 0 := by
  classical
  by_cases h : Extends s q p
  · rw [if_pos h]
    apply prod_eq_one
    intro i _
    have hi : (i:ι)≠r := fun he => hr (he ▸ i.property)
    simp [block,cut,hi,h i]
  · rw [if_neg h]
    obtain ⟨i,hi⟩ := not_forall.mp h
    exact prod_eq_zero (mem_univ i) (by simp [block,cut,Ne.symm hi])

private theorem slice (A : Matrix ι ι K) (r : ι) (s : Finset ι) (hr : r∉s) :
    ∑ p : Perm ι,(block (cut p r) s).det*weight A p =
      (block A s).det*(block A sᶜ).permanent := by
  classical
  simp only [Matrix.det_apply',monomial r s hr,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro q _
  simp only [mul_assoc,←Finset.mul_sum]
  congr 1
  simpa only [ite_mul,one_mul,zero_mul,weight] using sum_extensions s q A

private theorem slice_neg (A : Matrix ι ι K) (r : ι) (s : Finset ι) (hr : r∉s) :
    ∑ p : Perm ι,(block (-(cut p r)) s).det*weight A p =
      (-(block A s)).det*(block A sᶜ).permanent := by
  have E (p : Perm ι) : block (-(cut p r : Matrix ι ι K)) s= -block (cut p r) s := rfl
  simp only [E,Matrix.det_neg,mul_assoc,←Finset.mul_sum,slice A r s hr]

theorem selector_eq (A : Matrix ι ι K) (r : ι) : hamiltonian A=selector r A := by
  classical
  let invP := Equiv.inv (Perm ι)
  have reverseWeight (p : Perm ι) : ∏ i,A i (p⁻¹ i)=weight A p := by
    exact (Equiv.prod_comp p (fun i => A i (p⁻¹ i))).symm.trans (by simp [weight])
  calc
    _ = ∑ p : Perm ι, (1-(cut p r : Matrix ι ι K)).det*weight A p := by
      unfold hamiltonian
      rw [←Equiv.sum_comp invP]
      apply sum_congr rfl
      intro p _
      simp only [invP,Equiv.inv_apply,Perm.isCycleOn_inv,reverseWeight,indicator,ite_mul,one_mul,zero_mul]
    _ = ∑ s : Finset ι, if r∈s then 0 else (-(block A s)).det*(block A sᶜ).permanent := by
      simp only [sub_eq_add_neg,all_minors,Finset.sum_mul]
      rw [Finset.sum_comm]
      apply sum_congr rfl
      intro s _
      by_cases hr : r∈s
      · simp [hr,zero_at_root]
      · simpa only [hr,ite_false] using slice_neg A r s hr
    _ = _ := by
      unfold selector
      let e : Finset ι ≃ Finset ι := ⟨compl,compl,compl_compl,compl_compl⟩
      apply Fintype.sum_equiv e
      intro s
      change _=if r∈sᶜ then _ else _
      by_cases h : r∈s <;> simp [e,h]
      exact Or.inl (congrArg (fun t : Finset ι => (-(block A t)).det) (compl_compl s).symm)

end HamiltonianDeterminantSelector
