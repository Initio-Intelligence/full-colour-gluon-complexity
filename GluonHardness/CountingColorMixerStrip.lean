import GluonHardness.CountingColorMixerBlock
import GluonHardness.CountingColorMixerFaces
import GluonHardness.CountingColorMixerLabels

/-! A recursively computed nonempty strip of first/second NOT transitions.
Each step identifies exactly the previous output pair with the next input pair. -/
noncomputable section
namespace CountingColorMixerStrip
open Color.MedialNetwork Color.RibbonEuler CombinatorialMap.EdgeInsertion
open SourceCountingReduction.ClauseRibbon CoalitionRibbonSplice
set_option backward.isDefEq.respectTransparency false
namespace Tile
abbrev D := Dart 16
abbrev rotation := CountingColorMixerBlock.rotation
abbrev label := CountingColorMixerBlock.vertexLabel
abbrev flip : Equiv.Perm D := edgeSwitch (fun _=>true)
abbrev input := CountingColorMixerBlock.input
abbrev output := CountingColorMixerBlock.output
end Tile

@[reducible] def RawDart : Nat → Type
  | 0 => Tile.D
  | n+1 => RawDart n ⊕ Tile.D

@[reducible] def RawVertex : Nat → Type
  | 0 => Fin 8
  | n+1 => RawVertex n ⊕ Fin 6

instance dartFintype (n : Nat) : Fintype (RawDart n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype Tile.D)
  | succ n ih => exact @instFintypeSum _ _ ih inferInstance
instance dartDecidableEq (n : Nat) : DecidableEq (RawDart n) := by
  induction n with
  | zero => exact inferInstanceAs (DecidableEq Tile.D)
  | succ n ih => exact @instDecidableEqSum _ _ ih inferInstance
instance vertexFintype (n : Nat) : Fintype (RawVertex n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype (Fin 8))
  | succ n ih => exact @instFintypeSum _ _ ih inferInstance
instance vertexDecidableEq (n : Nat) : DecidableEq (RawVertex n) := by
  induction n with
  | zero => exact inferInstanceAs (DecidableEq (Fin 8))
  | succ n ih => exact @instDecidableEqSum _ _ ih inferInstance

def flip : (n : Nat) → Equiv.Perm (RawDart n)
  | 0 => Tile.flip
  | n+1 => Equiv.sumCongr (flip n) Tile.flip

def input : (n : Nat) → RawDart n
  | 0 => Tile.input
  | n+1 => Sum.inl (input n)
def output : (n : Nat) → RawDart n
  | 0 => Tile.output
  | _+1 => Sum.inr Tile.output

def rotation : (n : Nat) → Equiv.Perm (RawDart n)
  | 0 => Tile.rotation
  | n+1 => CountingColorMixerGluing.rotation (rotation n) Tile.rotation
      (rotation n (output n)) (flip n (output n)) (Tile.flip Tile.input) (Tile.rotation Tile.input)

def addedLabel {V : Type*} (a b : V) : Fin 8 → V ⊕ Fin 6 :=
  Fin.cases (.inl a) (Fin.cases (.inl b) Sum.inr)

def label : (n : Nat) → RawDart n → RawVertex n
  | 0 => Tile.label
  | n+1 => Sum.elim (fun d=>.inl (label n d))
      (fun d=>addedLabel (label n (output n)) (label n (flip n (output n))) (Tile.label d))

def boundary (n : Nat) : Equiv.Perm (RawDart n) := (rotation n)⁻¹*flip n

theorem vertex_card (n : Nat) : Fintype.card (RawVertex n)=8+6*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Fintype.card (RawVertex n ⊕ Fin 6)=_
    rw [Fintype.card_sum,Fintype.card_fin,ih]; omega

theorem flip_involutive (n : Nat) : Function.Involutive (flip n) := by
  induction n with
  | zero => exact (show ∀d : Tile.D,Tile.flip (Tile.flip d)=d by decide +kernel)
  | succ n ih =>
    rintro (d|d)
    · exact congrArg Sum.inl (ih d)
    · exact congrArg Sum.inr ((show ∀d : Tile.D,Tile.flip (Tile.flip d)=d by decide +kernel) d)

theorem tile_invariant (d : Tile.D) : Tile.label (Tile.rotation d)=Tile.label d := by
  exact (show ∀d,Tile.label (Tile.rotation d)=Tile.label d by decide +kernel) d

theorem boundary_step (n : Nat) : boundary (n+1)=
    CountingColorMixerFaces.splice (boundary n) (Tile.rotation⁻¹*Tile.flip) (output n) Tile.input := by
  rw [boundary,rotation,flip,CountingColorMixerGluing.boundary_formula]
  simp only [Equiv.symm_apply_apply]
  rfl

structure Properties (n : Nat) : Prop where
  invariant : ∀d,label n (rotation n d)=label n d
  surjective : Function.Surjective (label n)
  vertices : orbitCount (rotation n)=8+6*n
  faces : orbitCount (boundary n)=10+10*n
  connected : Fintype.card (CoalitionRibbonSplice.PairComponents (rotation n) (flip n))=1
  output_distinct : label n (output n)≠label n (flip n (output n))
  terminals_ne : input n≠output n
  outer : (boundary n).SameCycle (input n) (output n)

theorem Properties.sameCycle {n : Nat} (h : Properties n) (d e : RawDart n) :
    (rotation n).SameCycle d e ↔ label n d=label n e :=
  CountingColorMixerLabels.sameCycle_iff _ _ h.invariant h.surjective
    (h.vertices.trans (vertex_card n).symm) d e

theorem Properties.boundary_not_fixed {n : Nat} (h : Properties n) : boundary n (output n)≠output n := by
  intro he
  have he' : flip n (output n)=rotation n (output n) := by
    have hh := congrArg (rotation n) he
    change (rotation n) ((rotation n).symm (flip n (output n)))=rotation n (output n) at hh
    simpa only [Equiv.apply_symm_apply] using hh
  exact h.output_distinct ((h.invariant _).symm.trans (congrArg (label n) he'.symm))

theorem initial : Properties 0 where
  invariant := tile_invariant
  surjective := CountingColorMixerBlock.ribbon.surjective
  vertices := CountingColorMixerBlock.vertex_cycles
  faces := by
    have he : Tile.rotation⁻¹*Tile.flip=boundaryPermutation Tile.rotation (selected Finset.univ) := by
      simp only [boundaryPermutation,edgeSwitch_full]; rfl
    change orbitCount (Tile.rotation⁻¹*Tile.flip)=10
    rw [he]
    exact CountingColorMixerBlock.face_cycles
  connected := (Fintype.card_congr (standardComponents Tile.rotation)).trans CountingColorMixerBlock.connected
  output_distinct := by decide +kernel
  terminals_ne := by decide +kernel
  outer := by
    change (Tile.rotation⁻¹*Tile.flip).SameCycle Tile.input Tile.output
    have he : Tile.rotation⁻¹*Tile.flip=boundaryPermutation Tile.rotation (selected Finset.univ) := by
      simp only [boundaryPermutation,edgeSwitch_full]; rfl
    rw [he]
    exact CountingColorMixerBlock.terminals_same_face

theorem step {n : Nat} (h : Properties n) : Properties (n+1) := by
  have hab : ¬(rotation n).SameCycle (rotation n (output n)) (flip n (output n)) := by
    rw [h.sameCycle,h.invariant]
    exact h.output_distinct
  have huv : ¬Tile.rotation.SameCycle (Tile.flip Tile.input) (Tile.rotation Tile.input) := by
    rw [CountingColorMixerBlock.rotation_vertex_iff]
    decide +kernel
  have hva := CountingColorMixerGluing.vertex_count (rotation n) Tile.rotation
    (rotation n (output n)) (flip n (output n)) (Tile.flip Tile.input) (Tile.rotation Tile.input) hab huv
  have hfa := CountingColorMixerGluing.face_count (rotation n) (flip n) Tile.rotation Tile.flip
    (rotation n (output n)) (flip n (output n)) (Tile.flip Tile.input) (Tile.rotation Tile.input)
    (by
      change (boundary n).SameCycle ((rotation n).symm (rotation n (output n))) (boundary n (output n))
      rw [Equiv.symm_apply_apply]
      exact (Equiv.Perm.SameCycle.refl (boundary n) (output n)).apply_right)
    (by
      change (Tile.rotation⁻¹*Tile.flip).SameCycle ((Tile.rotation⁻¹*Tile.flip) Tile.input)
        (Tile.rotation.symm (Tile.rotation Tile.input))
      rw [Equiv.symm_apply_apply]
      exact (Equiv.Perm.SameCycle.refl (Tile.rotation⁻¹*Tile.flip) Tile.input).apply_left)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro d
    apply CountingColorMixerLabels.glued_invariant (rotation n) Tile.rotation
      (rotation n (output n)) (flip n (output n)) (Tile.flip Tile.input) (Tile.rotation Tile.input)
      (label (n+1))
    · intro x; exact congrArg Sum.inl (h.invariant x)
    · intro x
      change addedLabel _ _ (Tile.label (Tile.rotation x))=addedLabel _ _ (Tile.label x)
      rw [tile_invariant]
    · change Sum.inl (label n (rotation n (output n)))=Sum.inl (label n (output n))
      exact congrArg Sum.inl (h.invariant _)
    · rfl
  · rintro (v|v)
    · obtain ⟨d,hd⟩ := h.surjective v
      exact ⟨.inl d,congrArg Sum.inl hd⟩
    · refine ⟨.inr (CountingColorMixerBlock.vertexRep v.succ.succ),?_⟩
      change addedLabel _ _ (Tile.label (CountingColorMixerBlock.vertexRep v.succ.succ))=Sum.inr v
      have hh : ∀v,Tile.label (CountingColorMixerBlock.vertexRep v)=v := by decide +kernel
      rw [hh]
      rfl
  · change orbitCount (CountingColorMixerGluing.rotation _ _ _ _ _ _)=_
    have hv : orbitCount Tile.rotation=8 := initial.vertices
    rw [h.vertices,hv] at hva
    omega
  · change orbitCount ((CountingColorMixerGluing.rotation _ _ _ _ _ _)⁻¹*Equiv.sumCongr _ _)=_
    rw [hfa]
    change orbitCount (boundary n)+orbitCount (boundary 0)=_
    rw [h.faces,initial.faces]; omega
  · exact CountingColorMixerGluing.component_count (rotation n) (flip n) Tile.rotation Tile.flip
      _ _ _ _ hab h.connected initial.connected
  · change (Sum.inr (3 : Fin 6) : RawVertex n ⊕ Fin 6)≠Sum.inr 0
    intro he
    have := Sum.inr.inj he
    contradiction
  · exact Sum.inl_ne_inr
  · rw [boundary_step]
    apply CountingColorMixerFaces.joined_outside
      (boundary n) (Tile.rotation⁻¹*Tile.flip) (output n) Tile.input
      h.boundary_not_fixed
      (by decide +kernel) h.terminals_ne (by decide +kernel) h.outer initial.outer

theorem properties (n : Nat) : Properties n := by
  induction n with
  | zero => exact initial
  | succ n ih => exact step ih

#print axioms initial
#print axioms properties
end CountingColorMixerStrip
