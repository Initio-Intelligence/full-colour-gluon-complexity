import GluonHardness.CauchyBorchardt
import Mathlib.LinearAlgebra.Matrix.Block

/-! Determinants and permanents of arbitrary finite families of
differently sized blocks, including empty blocks. -/
noncomputable section
namespace ColorBlockDiagonal
open Equiv Matrix Finset
variable {κ K : Type*} [Fintype κ] [LinearOrder κ] {β : κ → Type*}
variable [∀ c,Fintype (β c)] [∀ c,DecidableEq (β c)] [Field K]
abbrev V (β : κ → Type*) := Sigma β

def fiber (c : κ) : β c ≃ {i : V β // i.1=c} where
  toFun j := ⟨⟨c,j⟩,rfl⟩
  invFun := fun ⟨⟨t,j⟩,ht⟩ => ht ▸ j
  left_inv _ := rfl
  right_inv := by rintro ⟨⟨t,j⟩,rfl⟩; rfl

theorem det_blocks (A : ∀ c,Matrix (β c) (β c) K) :
    (blockDiagonal' A).det=∏ c,(A c).det := by
  have ht : (blockDiagonal' A).BlockTriangular Sigma.fst := by
    rintro ⟨c,i⟩ ⟨d,j⟩ h
    exact blockDiagonal'_apply_ne A i j (Ne.symm (ne_of_lt h))
  rw [ht.det_fintype]
  apply prod_congr rfl
  intro c _
  rw [←Matrix.det_submatrix_equiv_self (fiber (β:=β) c)]
  congr 1
  ext i j
  exact blockDiagonal'_apply_eq A c i j

def restrict (p : Perm (V β)) (h : ∀ i,(p i).1=i.1) (c : κ) : Perm (β c) :=
  (fiber (β:=β) c).symm.permCongr (p.subtypePerm (p:=fun i => i.1=c) (fun i => by rw [h i]))

private theorem assembled (p : Perm (V β)) (h : ∀ i,(p i).1=i.1) :
    Equiv.sigmaCongrRight (restrict p h)=p := by
  apply Equiv.ext
  intro i
  rcases i with ⟨c,j⟩
  change Sigma.mk c ((fiber c).symm ⟨p ⟨c,j⟩,_⟩)=p ⟨c,j⟩
  exact congrArg Subtype.val ((fiber (β:=β) c).apply_symm_apply ⟨p ⟨c,j⟩,h _⟩)

theorem permanent_blocks (A : ∀ c,Matrix (β c) (β c) K) :
    (blockDiagonal' A).permanent=∏ c,(A c).permanent := by
  classical
  let f := fun p : Perm (V β) => ∏ i,blockDiagonal' A (p i) i
  let glue := fun p : ∀ c,Perm (β c) => Equiv.sigmaCongrRight p
  have inj : Function.Injective glue := Equiv.Perm.sigmaCongrRightHom_injective
  change ∑ p,f p=_
  rw [←Finset.sum_subset (s₁:=univ.image glue) (s₂:=univ) (subset_univ _) (fun p _ hp => by
    have bad : ∃ i,(p i).1≠i.1 := by
      by_contra! h
      exact hp (mem_image.mpr ⟨restrict p h,mem_univ _,assembled p h⟩)
    obtain ⟨i,hi⟩ := bad
    exact prod_eq_zero (mem_univ i) (blockDiagonal'_apply_ne A (p i).2 i.2 hi))]
  rw [Finset.sum_image inj.injOn]
  simp only [Matrix.permanent]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro p _
  unfold f
  rw [Fintype.prod_sigma]
  apply prod_congr rfl
  intro c _
  apply prod_congr rfl
  intro i _
  exact blockDiagonal'_apply_eq A c _ _

end ColorBlockDiagonal
