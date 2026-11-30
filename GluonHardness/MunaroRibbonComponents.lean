import GluonHardness.MunaroDartEmbedding
import GluonHardness.PermutationPairTransport

noncomputable section
namespace MunaroHexagon.Ribbon
open Equiv SimpleGraph CoalitionRibbonSplice CombinatorialMap.EdgeInsertion
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} (c : Cubic G)

abbrev OldComp := PairComponents (oldRot : Perm (Old V)) (oldFlip c)
abbrev NewComp := PairComponents (rot : Perm (D V)) (flip c)
def oldMk (d : Old V) : OldComp c := pairMk _ _ d
def newMk (z : D V) : NewComp c := pairMk _ _ z

@[simp] theorem mk_forward (d : Old V) : oldMk c (forward d)=oldMk c d := (pair_rotation _ _ d).symm
@[simp] theorem mk_across (d : Old V) : oldMk c (across c d)=oldMk c d := (pair_edge _ _ d).symm
@[simp] theorem mk_backward (d : Old V) : oldMk c (backward d)=oldMk c d := by
  have he := mk_forward c (backward d)
  rw [show forward (backward d)=d from oldRot.apply_symm_apply d] at he
  exact he.symm

theorem project_rot (z : D V) : oldMk c (rot z).1=oldMk c z.1 := by
  obtain ⟨d,j⟩ := z
  fin_cases j <;> first | rfl | exact mk_forward c d | exact mk_backward c d

theorem project_flip (z : D V) : oldMk c (flip c z).1=oldMk c z.1 := by
  obtain ⟨d,j⟩ := z
  fin_cases j <;> first | rfl | exact mk_forward c d | exact mk_backward c d | exact mk_across c d

theorem mk_face (z : D V) : newMk c z=newMk c (face c z) :=
  (pair_edge _ _ z).trans (pair_rotation _ _ _)

theorem local_connected (d : Old V) (j : Fin 7) : newMk c (d,0)=newMk c (d,j) := by
  have h1 : newMk c (d,0)=newMk c (d,1) := pair_rotation _ _ _
  have h2 : newMk c (d,0)=newMk c (d,2) := h1.trans (by have he := mk_face c (d,1); rw [face_step] at he; exact he)
  have h3 : newMk c (d,0)=newMk c (d,3) := h1.trans (pair_rotation _ _ _)
  have h4 : newMk c (d,0)=newMk c (d,4) := h3.trans (by have he := mk_face c (d,3); rw [face_step] at he; exact he)
  have h5 : newMk c (d,0)=newMk c (d,5) := h4.trans (by have he := mk_face c (d,4); rw [face_step] at he; exact he)
  have h6 : newMk c (d,0)=newMk c (d,6) := h5.trans (by have he := mk_face c (d,5); rw [face_step] at he; exact he)
  fin_cases j <;> first | rfl | assumption

theorem old_rotation_path (d : Old V) : newMk c (d,0)=newMk c (oldRot d,0) :=
  (local_connected c d 2).trans (by have he := mk_face c (d,2); rw [face_step] at he; exact he)

def componentEquiv : NewComp c ≃ OldComp c where
  toFun := Quot.lift (fun z => oldMk c z.1) (by
    intro x y h; rcases h with rfl|rfl
    · exact (project_rot c x).symm
    · exact (project_flip c x).symm)
  invFun := Quot.lift (fun d => newMk c (d,0)) (by
    intro x y h; rcases h with rfl|rfl
    · exact old_rotation_path c x
    · exact pair_edge _ _ (x,0))
  left_inv q := by induction q using Quot.ind with | mk z => exact local_connected c z.1 z.2
  right_inv q := by induction q using Quot.ind with | mk d => rfl

/-- Genus zero is preserved componentwise in the orientable rotation-system
criterion. The dart equivalence identifies edge reversal with graph reversal. -/
theorem planar (h : 2*(Fintype.card V:ℤ)-Fintype.card (Old V)+2*orbitCount (oldFace c)
    =4*Fintype.card (OldComp c)) :
    2*(orbitCount (rot : Perm (D V)):ℤ)-Fintype.card (D V)+2*orbitCount (face c)
      =4*Fintype.card (NewComp c) := by
  rw [euler,h,Fintype.card_congr (componentEquiv c)]

end MunaroHexagon.Ribbon
