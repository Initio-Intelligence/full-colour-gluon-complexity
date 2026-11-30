import GluonHardness.CountingLongEdgeLabels

/-! Four distinct, cyclically ordered outer cuts of the reversed long-edge patch. -/
noncomputable section
namespace CountingLongEdgePorts
open CountingLongEdgeRibbon CountingLongEdgeLabels
set_option backward.isDefEq.respectTransparency false

def baseRotation (n : Nat) : Equiv.Perm (D n) := (CountingLongEdgeRibbon.rotation n)⁻¹
def baseFace (n : Nat) : Equiv.Perm (D n) := CountingLongEdgeRibbon.rotation n*flip n

def front (n : Nat) (s : Fin 2) : D n :=
  flip n (if s=0 then leftPort n else rightPort n)
def back (n : Nat) (s : Fin 2) : D n := baseFace n (front n s)
def cut (n : Nat) (i : Fin 4) : D n := ![front n 0,back n 0,front n 1,back n 1] i

def codeVertex : Fin 4 → Fin 2 × Fin 2 := ![(0,0),(0,1),(1,1),(1,0)]

theorem flip_involutive (n : Nat) : Function.Involutive (flip n) := by
  rintro ((d|d)|d)
  · exact congrArg (fun d=>Sum.inl (Sum.inl d))
      ((show ∀d : C.D,C.flip (C.flip d)=d by decide +kernel) d)
  · exact congrArg (fun d=>Sum.inl (Sum.inr d)) (CountingColorMixerStrip.flip_involutive n d)
  · exact congrArg Sum.inr (CountingColorMixerStrip.flip_involutive n d)

theorem front_label (r : Nat) (hr : 0<r) (s : Fin 2) :
    label r hr (front (2*r-1) s)=.inr (s,.inl (if s=0 then 0 else 1)) := by
  fin_cases s
  · exact strip_input_flip r hr 0
  · change stripDartLabel r hr 1 (S.flip (2*r-1) (S.flip (2*r-1) (S.input (2*r-1))))=_
    rw [CountingColorMixerStrip.flip_involutive]
    exact strip_input r hr 1

theorem back_label (r : Nat) (hr : 0<r) (s : Fin 2) :
    label r hr (back (2*r-1) s)=.inr (s,.inl (if s=0 then 1 else 0)) := by
  change label r hr (CountingLongEdgeRibbon.rotation (2*r-1) (flip (2*r-1) (front (2*r-1) s)))=_
  rw [invariant]
  unfold front
  rw [flip_involutive]
  fin_cases s
  · exact strip_input r hr 0
  · exact strip_input_flip r hr 1

theorem cut_label (r : Nat) (hr : 0<r) (i : Fin 4) :
    label r hr (cut (2*r-1) i)=.inr ((codeVertex i).1,.inl (codeVertex i).2) := by
  fin_cases i <;> simp [cut,front_label,back_label,codeVertex]

theorem cut_injective (r : Nat) (hr : 0<r) : Function.Injective (cut (2*r-1)) := by
  intro i j he
  have hh := congrArg (label r hr) he
  rw [cut_label,cut_label] at hh
  have hi : Function.Injective (fun i : Fin 4=>(Sum.inr ((codeVertex i).1,Sum.inl (codeVertex i).2) : Vertex r)) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [codeVertex]
  exact hi hh

theorem front_sameFace (n : Nat) : (baseFace n).SameCycle (front n 0) (front n 1) :=
  (CountingRibbonMirror.face_sameCycle (CountingLongEdgeRibbon.rotation n) (flip n)
    (flip_involutive n) (leftPort n) (rightPort n)).mp (CountingLongEdgeRibbon.outer n)

theorem cut_sameFace (n : Nat) (i : Fin 4) : (baseFace n).SameCycle (cut n 0) (cut n i) := by
  fin_cases i
  · exact Equiv.Perm.SameCycle.refl _ _
  · exact (Equiv.Perm.SameCycle.refl _ _).apply_right
  · exact front_sameFace n
  · exact (front_sameFace n).apply_right

theorem cut_step_zero (n : Nat) : baseFace n (cut n 0)=cut n 1 := rfl
theorem cut_step_two (n : Nat) : baseFace n (cut n 2)=cut n 3 := rfl

#print axioms cut_injective
#print axioms cut_sameFace
end CountingLongEdgePorts
