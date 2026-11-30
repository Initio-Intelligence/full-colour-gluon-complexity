import GluonHardness.CountingLongEdgeRibbon
import GluonHardness.CountingGlobalGraphTerminals
import GluonHardness.CountingColorMixerLabels

/-! The actual long-edge patch has the chain vertices, four external port
vertices, and exactly the independently numbered strip interiors. -/
noncomputable section
namespace CountingLongEdgeLabels
open CountingLongEdgeRibbon
open CountingGlobalGraphTerminals CountingColorMixerStripGraph
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

abbrev Vertex (r : Nat) := Fin 14 ⊕ (Fin 2 × (Fin 2 ⊕ Fin (12*r-2)))

def chainPort (s t : Fin 2) : Fin 14 := (![![0,1],![6,7]] s) t

def terminalLabel (r : Nat) (s : Fin 2) : Fin 4 → Vertex r :=
  ![.inr (s,.inl 0),.inr (s,.inl 1),.inl (chainPort s 0),.inl (chainPort s 1)]

def stripLabel (r : Nat) (hr : 0<r) (s : Fin 2)
    (v : Fin (CountingColorMixerStripGraph.vertexCount (2*r-1))) : Vertex r :=
  Sum.elim (terminalLabel r s) (fun i=>.inr (s,.inr i)) (CountingStripTerminals.stripEquiv r hr v)

def stripDartLabel (r : Nat) (hr : 0<r) (s : Fin 2) (d : S.D (2*r-1)) : Vertex r :=
  stripLabel r hr s (vertexEnumeration (2*r-1) (CountingColorMixerStrip.label (2*r-1) d))

def leftLabel (r : Nat) (hr : 0<r) : LeftD (2*r-1) → Vertex r :=
  Sum.elim (fun d=>.inl (CoalitionRibbonTiles.Chain.vertexLabel d)) (stripDartLabel r hr 0)

def label (r : Nat) (hr : 0<r) : D (2*r-1) → Vertex r :=
  Sum.elim (leftLabel r hr) (stripDartLabel r hr 1)

theorem strip_terminal (r : Nat) (hr : 0<r) (s : Fin 2) (i : Fin 4) :
    stripLabel r hr s (terminalVertex r hr i)=terminalLabel r s i := by
  simp only [stripLabel,terminal_split,Sum.elim_inl]

theorem strip_input (r : Nat) (hr : 0<r) (s : Fin 2) :
    stripDartLabel r hr s (S.input (2*r-1))=.inr (s,.inl 1) := by
  rw [stripDartLabel,input_right_vertex r hr,strip_terminal]; rfl

theorem strip_input_flip (r : Nat) (hr : 0<r) (s : Fin 2) :
    stripDartLabel r hr s (S.flip (2*r-1) (S.input (2*r-1)))=.inr (s,.inl 0) := by
  rw [stripDartLabel,input_left_vertex r hr,strip_terminal]; rfl

theorem strip_output (r : Nat) (hr : 0<r) (s : Fin 2) :
    stripDartLabel r hr s (S.output (2*r-1))=.inl (chainPort s 0) := by
  rw [stripDartLabel,output_left_vertex r hr,strip_terminal]; rfl

theorem strip_output_flip (r : Nat) (hr : 0<r) (s : Fin 2) :
    stripDartLabel r hr s (S.flip (2*r-1) (S.output (2*r-1)))=.inl (chainPort s 1) := by
  rw [stripDartLabel,output_right_vertex r hr,strip_terminal]; rfl

theorem strip_invariant (r : Nat) (hr : 0<r) (s : Fin 2) (d : S.D (2*r-1)) :
    stripDartLabel r hr s (S.rotation (2*r-1) d)=stripDartLabel r hr s d := by
  simp only [stripDartLabel,(CountingColorMixerStrip.properties (2*r-1)).invariant]

theorem strip_mirror_invariant (r : Nat) (hr : 0<r) (s : Fin 2) (d : S.D (2*r-1)) :
    stripDartLabel r hr s ((S.rotation (2*r-1))⁻¹ d)=stripDartLabel r hr s d := by
  have h := strip_invariant r hr s ((S.rotation (2*r-1)).symm d)
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

theorem chain_invariant (d : C.D) :
    CoalitionRibbonTiles.Chain.vertexLabel (C.rotation d)=CoalitionRibbonTiles.Chain.vertexLabel d :=
  (show ∀d,CoalitionRibbonTiles.Chain.vertexLabel (C.rotation d)=CoalitionRibbonTiles.Chain.vertexLabel d by decide +kernel) d

theorem left_invariant (r : Nat) (hr : 0<r) (d : LeftD (2*r-1)) :
    leftLabel r hr (leftRotation (2*r-1) d)=leftLabel r hr d := by
  apply CountingColorMixerLabels.glued_invariant C.rotation (S.rotation (2*r-1))
    (C.rotation C.left) (C.flip C.left) (S.flip (2*r-1) (S.output (2*r-1)))
    (S.rotation (2*r-1) (S.output (2*r-1))) (leftLabel r hr)
  · intro x; exact congrArg Sum.inl (chain_invariant x)
  · exact strip_invariant r hr 0
  · change Sum.inl (CoalitionRibbonTiles.Chain.vertexLabel (C.rotation C.left))=
      stripDartLabel r hr 0 (S.flip (2*r-1) (S.output (2*r-1)))
    rw [chain_invariant,strip_output_flip]; rfl
  · change Sum.inl (CoalitionRibbonTiles.Chain.vertexLabel (C.flip C.left))=
      stripDartLabel r hr 0 (S.rotation (2*r-1) (S.output (2*r-1)))
    rw [strip_invariant,strip_output]; rfl

theorem invariant (r : Nat) (hr : 0<r) (d : D (2*r-1)) :
    label r hr (CountingLongEdgeRibbon.rotation (2*r-1) d)=label r hr d := by
  apply CountingColorMixerLabels.glued_invariant (leftRotation (2*r-1)) (S.rotation (2*r-1))⁻¹
    (leftRotation (2*r-1) (.inl C.right)) (leftFlip (2*r-1) (.inl C.right))
    (S.flip (2*r-1) (S.flip (2*r-1) (S.output (2*r-1))))
    ((S.rotation (2*r-1))⁻¹ (S.flip (2*r-1) (S.output (2*r-1)))) (label r hr)
  · exact left_invariant r hr
  · exact strip_mirror_invariant r hr 1
  · change leftLabel r hr (leftRotation (2*r-1) (.inl C.right))=
      stripDartLabel r hr 1 (S.flip (2*r-1) (S.flip (2*r-1) (S.output (2*r-1))))
    rw [left_invariant,CountingColorMixerStrip.flip_involutive,strip_output]; rfl
  · change leftLabel r hr (leftFlip (2*r-1) (.inl C.right))=
      stripDartLabel r hr 1 ((S.rotation (2*r-1))⁻¹ (S.flip (2*r-1) (S.output (2*r-1))))
    rw [strip_mirror_invariant,strip_output_flip]; rfl

def newVertex (r : Nat) (hr : 0<r) (i : Fin 2 ⊕ Fin (12*r-2)) :
    Fin (CountingColorMixerStripGraph.vertexCount (2*r-1)) :=
  (CountingStripTerminals.stripEquiv r hr).symm
    (Sum.elim (fun v=>Sum.inl (Fin.castAdd 2 v)) Sum.inr i)

theorem stripLabel_new (r : Nat) (hr : 0<r) (s : Fin 2) (i : Fin 2 ⊕ Fin (12*r-2)) :
    stripLabel r hr s (newVertex r hr i)=.inr (s,i) := by
  rcases i with i|i
  · fin_cases i <;> simp only [stripLabel,newVertex,Equiv.apply_symm_apply] <;> rfl
  · simp only [stripLabel,newVertex,Equiv.apply_symm_apply]; rfl

def includeStrip (n : Nat) (s : Fin 2) (d : S.D n) : D n :=
  if s=0 then .inl (.inr d) else .inr d

theorem label_includeStrip (r : Nat) (hr : 0<r) (s : Fin 2) (d : S.D (2*r-1)) :
    label r hr (includeStrip (2*r-1) s d)=stripDartLabel r hr s d := by
  fin_cases s <;> rfl

theorem surjective (r : Nat) (hr : 0<r) : Function.Surjective (label r hr) := by
  rintro (v|⟨s,i⟩)
  · refine ⟨.inl (.inl (CoalitionRibbonTiles.Chain.vertexRep v)),?_⟩
    exact congrArg Sum.inl ((show ∀v,CoalitionRibbonTiles.Chain.vertexLabel
      (CoalitionRibbonTiles.Chain.vertexRep v)=v by decide +kernel) v)
  · obtain ⟨d,hd⟩ := (CountingColorMixerStrip.properties (2*r-1)).surjective
      ((vertexEnumeration (2*r-1)).symm (newVertex r hr i))
    refine ⟨includeStrip (2*r-1) s d,?_⟩
    rw [label_includeStrip,stripDartLabel,hd,Equiv.apply_symm_apply,stripLabel_new]

theorem sameCycle (r : Nat) (hr : 0<r) (d e : D (2*r-1)) :
    (CountingLongEdgeRibbon.rotation (2*r-1)).SameCycle d e ↔ label r hr d=label r hr e := by
  apply CountingColorMixerLabels.sameCycle_iff _ _ (invariant r hr) (surjective r hr)
  rw [CountingLongEdgeRibbon.vertices]
  simp only [Vertex,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  omega

#print axioms invariant
#print axioms sameCycle
end CountingLongEdgeLabels
