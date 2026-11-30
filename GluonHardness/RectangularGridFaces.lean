import GluonHardness.RectangularGridDarts

noncomputable section
namespace RectangularGrid
open VariableSubdivision CoalitionRibbonSplice CombinatorialMap.EdgeInsertion

/-- A function invariant under the literal cyclic rotation is constant. -/
theorem constant_of_rotate {n : Nat} (hn : 0<n) {A : Type*} (f : Fin n → A)
    (hf : ∀ i,f (finRotate n i)=f i) (i j : Fin n) : f i=f j := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  have hi : ∀ i : Fin (n+1),f i=f 0 := by
    intro i
    refine Fin.induction rfl (fun i ih => ?_) i
    have h := hf i.castSucc
    have hr : finRotate (n+1) i.castSucc=i.succ := finRotate_of_lt i.isLt
    rw [hr] at h
    exact h.trans ih
  exact (hi i).trans (hi j).symm

abbrev Faces (w h : Nat) := Quotient (Equiv.Perm.SameCycle.setoid (faceStep w h))
def faceMk (w h : Nat) (d : FaceDart w h) : Faces w h := Quotient.mk _ d

theorem faceMk_step (w h : Nat) (d : FaceDart w h) :
    faceMk w h (faceStep w h d)=faceMk w h d :=
  Quotient.sound (Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl _ _))

theorem inner_face (w h : Nat) (c : Cell w h) (s : Fin 4) :
    faceMk w h (.inl (c,s))=faceMk w h (.inl (c,0)) := by
  apply constant_of_rotate (by decide : 0<4) (fun j => faceMk w h (.inl (c,j)))
  intro j
  exact faceMk_step w h (.inl (c,j))

theorem outer_face (w h : Nat) (hwh : 0<w+h) (d f : Outer w h) :
    faceMk w h (.inr d)=faceMk w h (.inr f) := by
  have hh (j : Fin ((w+h)+(w+h))) :
      faceMk w h (.inr ((outerIndex w h).symm (finRotate _ j)))=
      faceMk w h (.inr ((outerIndex w h).symm j)) := by
    have he := faceMk_step w h (.inr ((outerIndex w h).symm j))
    simpa only [faceStep,Equiv.sumCongr_apply,Equiv.trans_apply,Equiv.apply_symm_apply,Sum.map_inr] using he
  simpa using constant_of_rotate (by omega : 0<(w+h)+(w+h))
    (fun j => faceMk w h (.inr ((outerIndex w h).symm j))) hh
    ((outerIndex w h) d) ((outerIndex w h) f)

def faceLabel {w h : Nat} : FaceDart w h → Cell w h ⊕ Unit
  | .inl (c,_) => .inl c
  | .inr _ => .inr ()

def faceMap (w h : Nat) : Faces w h → Cell w h ⊕ Unit :=
  invariantMap (faceStep w h) faceLabel (by rintro (⟨c,s⟩ | d) <;> rfl)

def faceEquiv (w h : Nat) (hwh : 0<w+h) : Faces w h ≃ Cell w h ⊕ Unit where
  toFun := faceMap w h
  invFun := Sum.elim (fun c => faceMk w h (.inl (c,0)))
    (fun _ => faceMk w h (.inr ((outerIndex w h).symm ⟨0,by omega⟩)))
  left_inv q := by
    induction q using Quotient.ind with
    | _ d =>
      rcases d with ⟨c,s⟩ | d
      · exact (inner_face w h c s).symm
      · exact outer_face w h hwh _ _
  right_inv q := by rcases q with c | u <;> rfl

theorem face_count (w h : Nat) (hwh : 0<w+h) :
    orbitCount (boundary w h)=w*h+1 := by
  have ht := Fintype.card_congr (cycleTransport (faceDartEquiv w h)
    (boundary w h) (faceStep w h) (by intro d; simp [boundary]))
  have hc := Fintype.card_congr (faceEquiv w h hwh)
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_unit] at hc
  exact ht.trans hc

#print axioms constant_of_rotate
#print axioms faceEquiv
#print axioms face_count
end RectangularGrid
