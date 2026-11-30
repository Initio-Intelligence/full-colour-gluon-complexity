import GluonHardness.CountingColorMixerStrip

/-! Explicit numbering of the computed strip. The graph endpoints are its
recursive vertex labels, and its checked ribbon has no external premises. -/
noncomputable section
namespace CountingColorMixerStripGraph
open CountingColorMixerStrip
open CoalitionRibbonSplice CombinatorialMap.EdgeInsertion
open Color.MedialNetwork Color.RibbonEuler SubdivisionInterpolation
set_option backward.isDefEq.respectTransparency false

def edgeCount : Nat → Nat | 0 => 16 | n+1 => edgeCount n+16
def vertexCount : Nat → Nat | 0 => 8 | n+1 => vertexCount n+6

theorem edgeCount_eq (n : Nat) : edgeCount n=16*(n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [edgeCount,ih]; omega

theorem vertexCount_eq (n : Nat) : vertexCount n=8+6*n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [vertexCount,ih]; omega

def dartEnumeration : (n : Nat) → RawDart n ≃ Dart (edgeCount n)
  | 0 => Equiv.refl _
  | n+1 => (Equiv.sumCongr (dartEnumeration n) (Equiv.refl _)).trans
      ((Equiv.sumProdDistrib (Fin (edgeCount n)) (Fin 16) (Fin 2)).symm.trans
        (Equiv.prodCongr finSumFinEquiv (Equiv.refl _)))

def vertexEnumeration : (n : Nat) → RawVertex n ≃ Fin (vertexCount n)
  | 0 => Equiv.refl _
  | n+1 => (Equiv.sumCongr (vertexEnumeration n) (Equiv.refl _)).trans finSumFinEquiv

def standardRotation (n : Nat) : Equiv.Perm (Dart (edgeCount n)) :=
  ((dartEnumeration n).symm.trans (rotation n)).trans (dartEnumeration n)

theorem enumeration_rotation (n : Nat) (d : RawDart n) :
    dartEnumeration n (rotation n d)=standardRotation n (dartEnumeration n d) := by
  simp [standardRotation]

theorem enumeration_flip (n : Nat) (d : RawDart n) :
    dartEnumeration n (flip n d)=edgeSwitch (fun _=>true) (dartEnumeration n d) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases d with d|⟨e,s⟩
    · change (Fin.castAdd 16 (dartEnumeration n (flip n d)).1,(dartEnumeration n (flip n d)).2)=_
      rw [ih]
      change (Fin.castAdd 16 (edgeSwitch (fun _=>true) (dartEnumeration n d)).1,
        (edgeSwitch (fun _=>true) (dartEnumeration n d)).2)=
        edgeSwitch (fun _=>true) (Fin.castAdd 16 (dartEnumeration n d).1,(dartEnumeration n d).2)
      obtain ⟨e,s⟩ := dartEnumeration n d
      fin_cases s <;> rfl
    · fin_cases s <;> rfl

theorem enumeration_boundary (n : Nat) (d : RawDart n) :
    dartEnumeration n (boundary n d)=
      boundaryPermutation (standardRotation n) (selected Finset.univ) (dartEnumeration n d) := by
  change dartEnumeration n ((rotation n).symm (flip n d))=
    dartEnumeration n ((rotation n).symm ((dartEnumeration n).symm
      (edgeSwitch (selected Finset.univ) (dartEnumeration n d))))
  rw [edgeSwitch_full,←enumeration_flip,Equiv.symm_apply_apply]

def vertexLabel (n : Nat) (d : Dart (edgeCount n)) : Fin (vertexCount n) :=
  vertexEnumeration n (label n ((dartEnumeration n).symm d))

def graph (n : Nat) : EdgeList (vertexCount n) (edgeCount n) where
  left i := vertexLabel n (i,0)
  right i := vertexLabel n (i,1)

def rawClass : (n : Nat) → RawDart n → Fin 7
  | 0 => fun d=>CountingColorMixerBlock.classes d.1
  | n+1 => Sum.elim (rawClass n) (fun d=>CountingColorMixerBlock.classes d.1)

def classes (n : Nat) (i : Fin (edgeCount n)) : Fin 7 := rawClass n ((dartEnumeration n).symm (i,0))

theorem label_surjective (n : Nat) : Function.Surjective (vertexLabel n) :=
  (vertexEnumeration n).surjective.comp ((properties n).surjective.comp (dartEnumeration n).symm.surjective)

theorem label_sameCycle (n : Nat) (d e : Dart (edgeCount n)) :
    (standardRotation n).SameCycle d e ↔ vertexLabel n d=vertexLabel n e := by
  obtain ⟨d,rfl⟩ := (dartEnumeration n).surjective d
  obtain ⟨e,rfl⟩ := (dartEnumeration n).surjective e
  rw [←sameCycle_transport (dartEnumeration n) (rotation n) (standardRotation n)
    (enumeration_rotation n),(properties n).sameCycle]
  simp only [vertexLabel,Equiv.symm_apply_apply,Equiv.apply_eq_iff_eq]

theorem genus_zero (n : Nat) :
    (vertexCycleCount (standardRotation n) : Int)-edgeCount n+
      boundaryCycleCount (standardRotation n) (selected Finset.univ)=
        2*Color.RibbonEuler.componentCount (standardRotation n) Finset.univ := by
  have hv := Fintype.card_congr (cycleTransport (dartEnumeration n)
    (rotation n) (standardRotation n) (enumeration_rotation n))
  have hf := Fintype.card_congr (cycleTransport (dartEnumeration n)
    (boundary n) (boundaryPermutation (standardRotation n) (selected Finset.univ)) (enumeration_boundary n))
  have hc := Fintype.card_congr ((pairTransport (dartEnumeration n)
    (rotation n) (flip n) (standardRotation n) (edgeSwitch (fun _=>true))
    (enumeration_rotation n) (enumeration_flip n)).trans (standardComponents (standardRotation n)))
  change orbitCount (rotation n)=vertexCycleCount (standardRotation n) at hv
  change orbitCount (boundary n)=boundaryCycleCount (standardRotation n) (selected Finset.univ) at hf
  change Fintype.card (PairComponents (rotation n) (flip n))=
    Color.RibbonEuler.componentCount (standardRotation n) Finset.univ at hc
  rw [←hv,←hf,←hc,(properties n).vertices,(properties n).faces,(properties n).connected,edgeCount_eq]
  push_cast
  ring

def ribbon (n : Nat) : VariableSubdivision.GraphRibbon (graph n) where
  rotation := standardRotation n
  label := vertexLabel n
  surjective := label_surjective n
  sameCycle := label_sameCycle n
  left _ := rfl
  right _ := rfl
  euler := genus_zero n

def inputDart (n : Nat) : Dart (edgeCount n) := dartEnumeration n (input n)
def outputDart (n : Nat) : Dart (edgeCount n) := dartEnumeration n (output n)

theorem terminals_same_face (n : Nat) :
    (boundaryPermutation (ribbon n).rotation (selected Finset.univ)).SameCycle (inputDart n) (outputDart n) :=
  (sameCycle_transport (dartEnumeration n) (boundary n)
    (boundaryPermutation (standardRotation n) (selected Finset.univ)) (enumeration_boundary n) _ _).mp
      (properties n).outer

#print axioms ribbon
#print axioms terminals_same_face
end CountingColorMixerStripGraph
