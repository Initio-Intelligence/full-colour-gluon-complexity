import GluonHardness.CauchyBorchardt
import GluonHardness.ComplementaryPrincipalMinors
import Mathlib.Algebra.Group.End

/-! Sum over all extensions of a prescribed permutation of a subset.
There is exactly one free permutation on its complement. -/
noncomputable section
namespace PermutationExtensionSum
open Equiv Matrix Finset ComplementaryPrincipalMinors
variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

def weight (A : Matrix ι ι K) (p : Perm ι) := ∏ i,A (p i) i
def Extends (s : Finset ι) (q : Perm s) (p : Perm ι) := ∀ i : s,p i=q i

private theorem ext_image (s : Finset ι) (q : Perm s) (p : Perm ι) :
    Extends s q p ↔ p ∈ univ.image (fun t : Perm {i // i∉s} => q.subtypeCongr t) := by
  constructor
  · intro h
    have stable (i : ι) : p i∈s ↔ i∈s := by
      constructor
      · intro hi
        let j := q.symm ⟨p i,hi⟩
        have he : p j=p i := (h j).trans (congrArg Subtype.val (q.apply_symm_apply _))
        exact p.injective he ▸ j.property
      · intro hi
        rw [h ⟨i,hi⟩]
        exact (q ⟨i,hi⟩).property
    let t := p.subtypePerm (p:=fun i => i∉s) (fun i => not_congr (stable i))
    refine mem_image.mpr ⟨t,mem_univ _,Equiv.ext (fun i => ?_)⟩
    by_cases hi : i∈s
    · exact (Perm.subtypeCongr.left_apply q t hi).trans (h ⟨i,hi⟩).symm
    · exact Perm.subtypeCongr.right_apply q t hi
  · rintro hp i
    obtain ⟨t,_,rfl⟩ := mem_image.mp hp
    exact Perm.subtypeCongr.left_apply_subtype q t i

open Classical in
theorem sum_extensions (s : Finset ι) (q : Perm s) (A : Matrix ι ι K) :
    (∑ p : Perm ι,if Extends s q p then weight A p else 0) =
      weight (block A s) q*(block A sᶜ).permanent := by
  classical
  let glue := fun t : Perm {i // i∉s} => q.subtypeCongr t
  have inj : Function.Injective glue := by
    intro t u h
    have he : (q,t)=(q,u) := Perm.subtypeCongrHom_injective (fun i => i∈s) h
    exact congrArg Prod.snd he
  rw [←sum_subset (s₁:=univ.image glue) (s₂:=univ) (subset_univ _) (fun p _ hp =>
    if_neg (fun h => hp ((ext_image s q p).mp h))),Finset.sum_image inj.injOn]
  let e : {i // i∉s} ≃ ↥(sᶜ) := Equiv.subtypeEquivRight (fun _ => Finset.mem_compl.symm)
  rw [←CauchyBorchardt.permanent_reindex e,Matrix.permanent,Finset.mul_sum]
  apply sum_congr rfl
  intro t _
  rw [if_pos ((ext_image s q _).mpr (mem_image.mpr ⟨t,mem_univ _,rfl⟩))]
  unfold weight
  rw [←Fintype.prod_subtype_mul_prod_subtype (fun i => i∈s)]
  simp only [glue,Perm.subtypeCongr.left_apply_subtype,Perm.subtypeCongr.right_apply_subtype]
  congr 1
  congr 1
  ext i
  simp

end PermutationExtensionSum
