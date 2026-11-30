import GluonHardness.CountingRibbonAmalgamation
import GluonHardness.CountingRibbonMirror
import GluonHardness.CountingColorMixerStrip
import GluonHardness.CoalitionRibbonTiles

/-! A connected planar long-edge patch: the literal chain and two NOT strips.
The right strip is mirrored. The final global assembly reverses this patch. -/
noncomputable section
namespace CountingLongEdgeRibbon
open Color.MedialNetwork Color.RibbonEuler CombinatorialMap.EdgeInsertion CoalitionRibbonSplice
open CountingRibbonAmalgamation
set_option backward.isDefEq.respectTransparency false
namespace C
abbrev D := Dart 37
abbrev rotation := CoalitionRibbonTiles.Chain.rotation
abbrev flip : Equiv.Perm D := edgeSwitch (fun _=>true)
def left : D := (11,1)
def right : D := (29,0)
end C
namespace S
abbrev D := CountingColorMixerStrip.RawDart
abbrev rotation := CountingColorMixerStrip.rotation
abbrev flip := CountingColorMixerStrip.flip
abbrev input := CountingColorMixerStrip.input
abbrev output := CountingColorMixerStrip.output
end S
abbrev LeftD (n : Nat) := C.D ⊕ S.D n
abbrev D (n : Nat) := LeftD n ⊕ S.D n

def leftRotation (n : Nat) : Equiv.Perm (LeftD n) :=
  edgeGlue C.rotation C.flip (S.rotation n) (S.flip n) C.left (S.output n)
def leftFlip (n : Nat) : Equiv.Perm (LeftD n) := Equiv.sumCongr C.flip (S.flip n)
def rotation (n : Nat) : Equiv.Perm (D n) :=
  edgeGlue (leftRotation n) (leftFlip n) (S.rotation n)⁻¹ (S.flip n)
    (.inl C.right) (S.flip n (S.output n))
def flip (n : Nat) : Equiv.Perm (D n) := Equiv.sumCongr (leftFlip n) (S.flip n)
def leftPort (n : Nat) : D n := .inl (.inr (S.input n))
def rightPort (n : Nat) : D n := .inr (S.flip n (S.input n))

theorem chain_left_separate : ¬C.rotation.SameCycle C.left (C.flip C.left) := by
  rw [CoalitionRibbonTiles.Chain.rotation_vertex_iff]
  decide +kernel

theorem chain_right_separate : ¬C.rotation.SameCycle C.right (C.flip C.right) := by
  rw [CoalitionRibbonTiles.Chain.rotation_vertex_iff]
  decide +kernel

theorem strip_separate (n : Nat) : ¬(S.rotation n).SameCycle (S.output n) (S.flip n (S.output n)) := by
  rw [(CountingColorMixerStrip.properties n).sameCycle]
  exact (CountingColorMixerStrip.properties n).output_distinct

theorem mirror_separate (n : Nat) :
    ¬((S.rotation n)⁻¹).SameCycle (S.flip n (S.output n)) (S.flip n (S.flip n (S.output n))) := by
  rw [Equiv.Perm.sameCycle_inv,CountingColorMixerStrip.flip_involutive]
  exact fun h=>strip_separate n h.symm

theorem left_right_separate (n : Nat) :
    ¬(leftRotation n).SameCycle (.inl C.right) (leftFlip n (.inl C.right)) := by
  change ¬(leftRotation n).SameCycle (.inl C.right) (.inl (C.flip C.right))
  rw [leftRotation,edgeGlue_old _ _ _ _ _ _ chain_left_separate (strip_separate n)]
  exact chain_right_separate

theorem chain_faces : orbitCount (C.rotation⁻¹*C.flip)=25 := by
  have he : C.rotation⁻¹*C.flip=boundaryPermutation C.rotation (selected Finset.univ) := by
    simp only [boundaryPermutation,edgeSwitch_full]; rfl
  rw [he]
  exact CoalitionRibbonTiles.Chain.face_cycles

theorem chain_connected : Fintype.card (PairComponents C.rotation C.flip)=1 :=
  (Fintype.card_congr (standardComponents C.rotation)).trans CoalitionRibbonTiles.Chain.connected

theorem left_vertices (n : Nat) : orbitCount (leftRotation n)=20+6*n := by
  have h := edgeGlue_vertices C.rotation C.flip (S.rotation n) (S.flip n) C.left (S.output n)
    chain_left_separate (strip_separate n)
  have hc : orbitCount C.rotation=14 := CoalitionRibbonTiles.Chain.vertex_cycles
  rw [hc,(CountingColorMixerStrip.properties n).vertices] at h
  change orbitCount (leftRotation n)+2=_ at h
  omega

theorem vertices (n : Nat) : orbitCount (rotation n)=26+12*n := by
  have h := edgeGlue_vertices (leftRotation n) (leftFlip n) (S.rotation n)⁻¹ (S.flip n)
    (.inl C.right) (S.flip n (S.output n)) (left_right_separate n) (mirror_separate n)
  rw [left_vertices,CountingRibbonMirror.orbitCount_inverse,(CountingColorMixerStrip.properties n).vertices] at h
  change orbitCount (rotation n)+2=_ at h
  omega

theorem left_faces (n : Nat) : orbitCount ((leftRotation n)⁻¹*leftFlip n)=35+10*n := by
  rw [leftRotation,leftFlip,edgeGlue_faces,chain_faces]
  change 25+orbitCount (CountingColorMixerStrip.boundary n)=_
  rw [(CountingColorMixerStrip.properties n).faces]; omega

theorem faces (n : Nat) : orbitCount ((rotation n)⁻¹*flip n)=45+20*n := by
  rw [rotation,flip,edgeGlue_faces,inv_inv,
    CountingRibbonMirror.face_count _ _ (CountingColorMixerStrip.flip_involutive n),left_faces]
  change 35+10*n+orbitCount (CountingColorMixerStrip.boundary n)=_
  rw [(CountingColorMixerStrip.properties n).faces]; omega

theorem left_connected (n : Nat) : Fintype.card (PairComponents (leftRotation n) (leftFlip n))=1 :=
  edgeGlue_components _ _ _ _ _ _ chain_left_separate chain_connected (CountingColorMixerStrip.properties n).connected

theorem connected (n : Nat) : Fintype.card (PairComponents (rotation n) (flip n))=1 := by
  apply edgeGlue_components _ _ _ _ _ _ (left_right_separate n) (left_connected n)
  rw [←Fintype.card_congr (CountingRibbonMirror.pairInverse (S.rotation n) (S.flip n))]
  exact (CountingColorMixerStrip.properties n).connected

theorem genus_zero (n : Nat) : (orbitCount (rotation n) : Int)-(69+32*n)+
    orbitCount ((rotation n)⁻¹*flip n)=2*Fintype.card (PairComponents (rotation n) (flip n)) := by
  rw [vertices,faces,connected]
  push_cast
  ring

theorem chain_outer : (C.rotation⁻¹*C.flip).SameCycle C.right C.left := by
  have he : C.rotation⁻¹*C.flip=boundaryPermutation C.rotation (selected Finset.univ) := by
    simp only [boundaryPermutation,edgeSwitch_full]; rfl
  rw [he]
  have hl := (CoalitionRibbonTiles.Chain.outer_face C.left).mpr ⟨7,rfl⟩
  have hr := (CoalitionRibbonTiles.Chain.outer_face C.right).mpr ⟨3,rfl⟩
  exact hr.symm.trans hl

theorem left_outer (n : Nat) : ((leftRotation n)⁻¹*leftFlip n).SameCycle
    (Sum.inr (S.input n)) (Sum.inl C.right) := by
  rw [leftRotation,leftFlip,edgeGlue_boundary]
  apply Equiv.Perm.SameCycle.symm
  apply CountingColorMixerFaces.joined_outside
    (C.rotation⁻¹*C.flip) ((S.rotation n)⁻¹*S.flip n) C.left (S.output n)
    (boundary_nonfixed _ _ _ chain_left_separate)
    (boundary_nonfixed _ _ _ (strip_separate n))
    (by decide +kernel) (CountingColorMixerStrip.properties n).terminals_ne
    chain_outer (CountingColorMixerStrip.properties n).outer.symm

theorem outer (n : Nat) : ((rotation n)⁻¹*flip n).SameCycle (leftPort n) (rightPort n) := by
  rw [rotation,flip,edgeGlue_boundary]
  apply CountingColorMixerFaces.joined_outside
    ((leftRotation n)⁻¹*leftFlip n) (((S.rotation n)⁻¹)⁻¹*S.flip n)
    (Sum.inl C.right) (S.flip n (S.output n))
    (boundary_nonfixed _ _ _ (left_right_separate n))
    (boundary_nonfixed _ _ _ (mirror_separate n))
    (by exact Sum.inr_ne_inl)
    ((S.flip n).injective.ne (CountingColorMixerStrip.properties n).terminals_ne)
    (left_outer n)
  rw [inv_inv]
  exact ((CountingRibbonMirror.face_sameCycle (S.rotation n) (S.flip n)
    (CountingColorMixerStrip.flip_involutive n) (S.input n) (S.output n)).mp
      (CountingColorMixerStrip.properties n).outer).symm

#print axioms vertices
#print axioms genus_zero
#print axioms outer
end CountingLongEdgeRibbon
