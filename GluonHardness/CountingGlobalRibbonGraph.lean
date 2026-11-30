import GluonHardness.CountingGlobalRibbonEuler

/-! Certified planar ribbon for the exact global counting graph emitted by the
native endpoint compiler, parameterized only by source incidence genus zero. -/
noncomputable section
namespace CountingGlobalRibbonGraph
open CountingGlobalRibbonCuts CountingGlobalRibbonSplice CountingGlobalRibbonLabels
open CountingGlobalRibbonEnumeration CountingGlobalRibbonEuler
open CoalitionRibbonSplice CombinatorialMap.EdgeInsertion Color.MedialNetwork Color.RibbonEuler
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

theorem longMap_strip (ι : Incidence N M) (r : Nat) (hr : 0<r) (e : Fin M) (s : Fin 2)
    (v : Fin (CountingColorMixerStripGraph.vertexCount (2*r-1))) :
    longMap ι r e (CountingLongEdgeLabels.stripLabel r hr s v)=CountingGlobalGraphCore.stripLabel ι r hr (e,s) v := by
  unfold CountingLongEdgeLabels.stripLabel CountingGlobalGraphCore.stripLabel
  rcases CountingStripTerminals.stripEquiv r hr v with i|i
  · fin_cases i <;> rfl
  · rfl

theorem raw_label (ι : Incidence N M) (r : Nat) (hr : 0<r)
    (i : CountingGlobalGraphCore.Edge N M r) (s : Fin 2) :
    label ι r hr ((raw N M r).symm (i,s))=
      if s=0 then CountingGlobalGraphCore.left ι r hr i else CountingGlobalGraphCore.right ι r hr i := by
  rcases i with ⟨v,i⟩|⟨e,i⟩|⟨⟨e,t⟩,i⟩
  · fin_cases s
    · exact congrArg (fun a=>Sum.inl (v,a)) (CountingWheelGraph.ribbon.left i)
    · exact congrArg (fun a=>Sum.inl (v,a)) (CountingWheelGraph.ribbon.right i)
  · have hh : ∀d : Dart 37,CoalitionRibbonTiles.Chain.vertexLabel d=
        if d.2=0 then (CoalitionRibbonTiles.Chain.endpoints d.1).1 else
          (CoalitionRibbonTiles.Chain.endpoints d.1).2 := by decide +kernel
    fin_cases s
    · exact congrArg (fun a=>Sum.inr (Sum.inl (e,a))) (hh (i,0))
    · exact congrArg (fun a=>Sum.inr (Sum.inl (e,a))) (hh (i,1))
  · fin_cases t
    all_goals change longMap ι r e (CountingLongEdgeLabels.stripLabel r hr _
      (CountingColorMixerStripGraph.vertexEnumeration (2*r-1)
        (CountingColorMixerStrip.label (2*r-1)
          ((CountingColorMixerStripGraph.dartEnumeration (2*r-1)).symm (i,s)))))=_
    all_goals rw [longMap_strip]
    all_goals fin_cases s <;> rfl

def numberedLabel (ι : Incidence N M) (r : Nat) (hr : 0<r)
    (d : Dart (CountingGlobalGraphCore.edgeCount N M r)) : Fin (CountingGlobalGraphCore.vertexCount N M r) :=
  CountingGlobalGraphCore.vertexEnumeration N M r (label ι r hr ((dartEnumeration N M r).symm d))

theorem numbered_surjective (ι : Incidence N M) (r : Nat) (hr : 0<r) :
    Function.Surjective (numberedLabel ι r hr) :=
  (CountingGlobalGraphCore.vertexEnumeration N M r).surjective.comp
    ((CountingGlobalRibbonLabels.surjective ι r hr).comp (dartEnumeration N M r).symm.surjective)

theorem numbered_sameCycle (ι : Incidence N M) (r : Nat) (hr : 0<r)
    (d e : Dart (CountingGlobalGraphCore.edgeCount N M r)) :
    (standardRotation ι r hr).SameCycle d e ↔ numberedLabel ι r hr d=numberedLabel ι r hr e := by
  obtain ⟨d,rfl⟩ := (dartEnumeration N M r).surjective d
  obtain ⟨e,rfl⟩ := (dartEnumeration N M r).surjective e
  rw [←sameCycle_transport (dartEnumeration N M r) (rotation ι r hr) (standardRotation ι r hr)
    (enumeration_rotation ι r hr),CountingGlobalRibbonLabels.sameCycle]
  simp only [numberedLabel,Equiv.symm_apply_apply,Equiv.apply_eq_iff_eq]

theorem numbered_left (ι : Incidence N M) (r : Nat) (hr : 0<r)
    (i : Fin (CountingGlobalGraphCore.edgeCount N M r)) :
    numberedLabel ι r hr (i,0)=(CountingGlobalGraphCore.graph ι r hr).left i := by
  change CountingGlobalGraphCore.vertexEnumeration N M r
    (label ι r hr ((raw N M r).symm ((CountingGlobalGraphCore.edgeEnumeration N M r).symm i,0)))=_
  rw [raw_label]; rfl

theorem numbered_right (ι : Incidence N M) (r : Nat) (hr : 0<r)
    (i : Fin (CountingGlobalGraphCore.edgeCount N M r)) :
    numberedLabel ι r hr (i,1)=(CountingGlobalGraphCore.graph ι r hr).right i := by
  change CountingGlobalGraphCore.vertexEnumeration N M r
    (label ι r hr ((raw N M r).symm ((CountingGlobalGraphCore.edgeEnumeration N M r).symm i,1)))=_
  rw [raw_label]; rfl

def ribbon (ι : Incidence N M) (r : Nat) (hr : 0<r)
    (hsource : (vertexCycleCount (sourceRotation ι) : Int)-M+
      boundaryCycleCount (sourceRotation ι) (Color.RibbonEuler.selected Finset.univ)=
      2*componentCount (sourceRotation ι) Finset.univ) :
    VariableSubdivision.GraphRibbon (CountingGlobalGraphCore.graph ι r hr) where
  rotation := standardRotation ι r hr
  label := numberedLabel ι r hr
  surjective := numbered_surjective ι r hr
  sameCycle := numbered_sameCycle ι r hr
  left := numbered_left ι r hr
  right := numbered_right ι r hr
  euler := CountingGlobalRibbonEuler.genus_zero ι r hr hsource

#print axioms ribbon
end CountingGlobalRibbonGraph
