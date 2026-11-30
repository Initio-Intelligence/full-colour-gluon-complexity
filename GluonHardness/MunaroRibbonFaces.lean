import GluonHardness.MunaroRibbon

noncomputable section
namespace MunaroHexagon.Ribbon
open Equiv SimpleGraph SourceCountingReduction.ClauseRibbon CombinatorialMap.EdgeInsertion
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} (c : Cubic G)

abbrev FaceLabels := Cycles (oldFace c) ⊕ Old V

def faceLabel (z : D V) : FaceLabels c :=
  let d := z.1
  ![Sum.inl (cycleMk (oldFace c) d),Sum.inl (cycleMk (oldFace c) (across c d)),
    Sum.inl (cycleMk (oldFace c) (across c d)),Sum.inr d,Sum.inr d,Sum.inr d,Sum.inr d] z.2

def faceRep : FaceLabels c → D V
  | .inl q => (q.out,0)
  | .inr d => (d,3)

theorem label_step (z : D V) : faceLabel c (face c z)=faceLabel c z := by
  obtain ⟨d,j⟩ := z
  rw [face_step]
  fin_cases j
  · change Sum.inl (cycleMk (oldFace c) (across c (across c d)))=_
    rw [across_across]; rfl
  · rfl
  · have he := cycleMk_step (oldFace c) (across c d)
    change cycleMk (oldFace c) (forward (across c (across c d)))=_ at he
    rw [across_across] at he
    exact congrArg Sum.inl he
  all_goals rfl

theorem face_cube (d : Old V) : (face c^3) (d,0)=(oldFace c d,0) := by
  change face c (face c (face c (d,0)))=_
  simp only [face_step,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ]
  rfl

theorem rep_reaches (z : D V) : (face c).SameCycle (faceRep c (faceLabel c z)) z := by
  obtain ⟨d,j⟩ := z
  have h0 (x : Old V) : (face c).SameCycle ((cycleMk (oldFace c) x).out,0) (x,0) :=
    (sameCycle_map (oldFace c) (face c^3) (fun y => (y,0)) (fun y => (face_cube c y).symm)
      (cycle_out _ _)).of_pow
  have h1 := (h0 (across c d)).apply_right
  rw [face_step] at h1
  change (face c).SameCycle _ (across c (across c d),1) at h1
  rw [across_across] at h1
  have h2 := h1.apply_right
  rw [face_step] at h2
  have h3 := Perm.SameCycle.refl (face c) (d,3)
  have h4 := h3.apply_right
  rw [face_step] at h4
  change (face c).SameCycle _ (d,4) at h4
  have h5 := h4.apply_right
  rw [face_step] at h5
  change (face c).SameCycle _ (d,5) at h5
  have h6 := h5.apply_right
  rw [face_step] at h6
  fin_cases j
  · exact h0 d
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6

def faceEquiv : Cycles (face c) ≃ FaceLabels c :=
  orbitLabelEquiv _ (faceLabel c) (faceRep c) (label_step c) (by
    intro z; cases z with
    | inl q => exact congrArg Sum.inl (Quotient.out_eq q)
    | inr d => rfl) (rep_reaches c)

theorem faces : orbitCount (face c)=orbitCount (oldFace c)+3*Fintype.card V := by
  have he := Fintype.card_congr (faceEquiv c)
  simpa [FaceLabels,Old,Cycles,orbitCount,Nat.mul_comm] using he

/-- Twice the Euler characteristic using the dart count for twice the edge count. -/
theorem euler : 2*(orbitCount (rot : Perm (D V)):ℤ) - Fintype.card (D V) + 2*orbitCount (face c)
    = 2*(Fintype.card V:ℤ)-Fintype.card (Old V)+2*orbitCount (oldFace c) := by
  rw [vertices,faces]
  simp [D,Old]
  ring

end MunaroHexagon.Ribbon
