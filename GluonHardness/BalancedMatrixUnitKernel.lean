import GluonHardness.CauchyBlockCertificate
import GluonHardness.DeterminantCollapse
import GluonHardness.FilteredCauchyFactors

/-! Independent row and column grouping of a regulated matrix-unit kernel.
Each principal subset satisfies the determinant/permanent relation. -/
noncomputable section
namespace BalancedMatrixUnitKernel
open Matrix Finset Equiv MatrixUnitCycleKernel CauchyBlockCertificate ComplementaryPrincipalMinors
variable {ι κ K : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [LinearOrder κ] [Field K]

abbrev Fiber (a : ι → κ) (c : κ) := {i // a i=c}

private theorem card_fiber (a : ι → κ) (c : κ) : Fintype.card (Fiber a c)=count a c := by
  simp [Fiber,count,Fintype.card_subtype]

def balanced (a b : ι → κ) := ∀ c,count b c=count a c

private def matchColor (a b : ι → κ) (h : balanced a b) (c : κ) : Fiber b c ≃ Fiber a c :=
  Fintype.equivOfCardEq (by rw [card_fiber,card_fiber,h])

theorem explicit_certificate (a b : ι → κ) (z : ι → K) (d : K) (hz : Function.Injective z)
    (hd : ∀ i j,z i-z j≠d) (h : balanced a b) :
    ∃ v : Certificate (regulated a b z d),
      v.left=FilteredCauchyFactors.left a b z (fun j => z j+d) ∧
      v.right=FilteredCauchyFactors.right a b z (fun j => z j+d) := by
  let m := matchColor a b h
  let row := Equiv.sigmaFiberEquiv b
  let col := (Equiv.sigmaCongrRight m).trans (Equiv.sigmaFiberEquiv a)
  let x := fun c (i : Fiber b c) => z i
  let y := fun c (j : Fiber b c) => z (m c j)+d
  let A := fun c => CauchyMatrixInverse.cauchy (x c) (y c)
  let cert (c : κ) : Certificate (A c) := scalar _ _ (hz.comp Subtype.val_injective)
    (fun i j he => (m c).injective (Subtype.ext (hz (add_right_cancel he))))
    (fun i j he => hd i (m c j) (by dsimp [x,y] at he; rw [he]; ring))
  have hb : (regulated a b z d).submatrix row col=blockDiagonal' A := by
    ext ⟨c,i⟩ ⟨v,j⟩
    change (if b i = a (m v j) then (z i-z (m v j)-d)⁻¹ else 0)=_
    rw [i.property,(m v j).property]
    by_cases he : c=v
    · subst v
      simp [A,x,y,CauchyMatrixInverse.cauchy,sub_sub]
    · simp [he,Matrix.blockDiagonal'_apply_ne]
  have he : regulated a b z d=(blockDiagonal' A).submatrix row.symm col.symm := by
    rw [←hb]
    ext i j
    simp
  rw [he]
  refine ⟨transport _ _ _ (family A cert),?_,?_⟩
  · funext j
    obtain ⟨⟨c,k⟩,rfl⟩ := col.surjective j
    change (cert (col.symm (col ⟨c,k⟩)).1).left (col.symm (col ⟨c,k⟩)).2=_
    rw [col.symm_apply_apply]
    exact (FilteredCauchyFactors.left_eq a b z (fun j => z j+d) c (m c) k).symm
  · funext j
    obtain ⟨⟨c,k⟩,rfl⟩ := row.surjective j
    change (cert (row.symm (row ⟨c,k⟩)).1).right (row.symm (row ⟨c,k⟩)).2=_
    rw [row.symm_apply_apply]
    exact (FilteredCauchyFactors.right_eq a b z (fun j => z j+d) c (m c) k).symm

theorem certificate (a b : ι → κ) (z : ι → K) (d : K) (hz : Function.Injective z)
    (hd : ∀ i j,z i-z j≠d) (h : balanced a b) : Nonempty (Certificate (regulated a b z d)) :=
  ⟨(explicit_certificate a b z d hz hd h).choose⟩

theorem principal (a b : ι → κ) (z : ι → K) (d : K) (hz : Function.Injective z)
    (hd : ∀ i j,z i-z j≠d) (s : Finset ι) :
    (block (regulated a b z d) s).det*(block (regulated a b z d) s).permanent=
      (block (DeterminantCollapse.squared (regulated a b z d)) s).det := by
  let a' := fun i : s => a i
  let b' := fun i : s => b i
  let z' := fun i : s => z i
  change (regulated a' b' z' d).det*(regulated a' b' z' d).permanent=(CauchyBlockCertificate.sq (regulated a' b' z' d)).det
  by_cases h : balanced a' b'
  · obtain ⟨c⟩ := certificate a' b' z' d (hz.comp Subtype.val_injective) (fun i j => hd _ _) h
    exact c.borchardt
  · obtain ⟨c,hc⟩ := not_forall.mp h
    obtain ⟨hu,hv⟩ := unbalanced_block a' b' hc (Matrix.of (fun i j => (z' i-z' j-d)⁻¹))
    change (regulated a' b' z' d).permanent=0 at hu
    change (CauchyBlockCertificate.sq (regulated a' b' z' d)).det=0 at hv
    rw [hu,hv,mul_zero]

theorem collapse (r : ι) (a b : ι → κ) (z : ι → K) (d : K) (hz : Function.Injective z)
    (hd : ∀ i j,z i-z j≠d) (h : balanced a b) :
    ∃ l v : ι → K, DeterminantCollapse.selector r (regulated a b z d)=
      (-1)^Fintype.card ι*(regulated a b z d).det*
        (except r - diagonal (fun i => l i*v i)*DeterminantCollapse.squared (regulated a b z d)).det := by
  obtain ⟨c⟩ := certificate a b z d hz hd h
  exact ⟨c.left,c.right,DeterminantCollapse.collapse _ _ _ _ (isUnit_iff_ne_zero.mpr c.det_ne)
    c.inverse_eq (principal a b z d hz hd)⟩

theorem rescaling (a b : ι → κ) (z : ι → K) (d : K) (hz : Function.Injective z)
    (hd : ∀ i j,z i-z j≠d) (s : Finset ι)
    (hs : balanced (fun i : s => a i) (fun i : s => b i))
    (l v l' v' : ι → K)
    (he : diagonal l*(regulated a b z d).transpose*diagonal v =
      diagonal l'*(regulated a b z d).transpose*diagonal v') :
    (∏ i : s,l i*v i)=∏ i : s,l' i*v' i := by
  obtain ⟨c⟩ := certificate (fun i : s => a i) (fun i : s => b i) (fun i : s => z i) d
    (hz.comp Subtype.val_injective) (fun i j => hd i j) hs
  have hn : (block (regulated a b z d) s).det≠0 := c.det_ne
  apply mul_right_cancel₀ hn
  rw [←scaled_minor,←scaled_minor,he]

end BalancedMatrixUnitKernel
