import GluonHardness.CountingGlobalRibbonVertices

/-! The actual global vertex quotient agrees with the literal compiler's shared
wheel, chain, and strip-interior vertices. -/
noncomputable section
namespace CountingGlobalRibbonLabels
open CountingGlobalRibbonCuts CountingGlobalRibbonSplice
open CombinatorialMap.EdgeInsertion CoalitionRibbonSplice
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

abbrev Vertex := CountingGlobalGraphCore.Vertex

def longMap (ι : Incidence N M) (r : Nat) (e : Fin M) : CountingLongEdgeLabels.Vertex r → Vertex N M r
  | .inl i => .inr (.inl (e,i))
  | .inr (s,.inl t) => .inl (CountingGlobalGraphCore.wheelPort ι (e,s) t)
  | .inr (s,.inr i) => .inr (.inr ((e,s),i))

def label (ι : Incidence N M) (r : Nat) (hr : 0<r) : D N M r → Vertex N M r :=
  Sum.elim (fun x=>.inl (x.1,CountingWheelGraph.vertexLabel x.2))
    (fun x=>longMap ι r x.1 (CountingLongEdgeLabels.label r hr x.2))

theorem base_invariant (ι : Incidence N M) (r : Nat) (hr : 0<r) (d : D N M r) :
    label ι r hr (baseRotation N M r d)=label ι r hr d := by
  rcases d with ⟨v,d⟩|⟨e,d⟩
  · exact congrArg (fun a=>Sum.inl (v,a)) ((show ∀d,CountingWheelGraph.vertexLabel
      (CountingWheelGraph.rotation d)=CountingWheelGraph.vertexLabel d by decide +kernel) d)
  · have h := CountingLongEdgeLabels.invariant r hr ((CountingLongEdgeRibbon.rotation (2*r-1)).symm d)
    rw [Equiv.apply_symm_apply] at h
    exact congrArg (longMap ι r e) h.symm

def roleLabel (ι : Incidence N M) (r : Nat) : CountingCoarseBoundary.Cut N M → Vertex N M r :=
  Sum.elim (fun q=>.inl (q.1,CoalitionLocalGadget.corner q.2))
    (Sum.elim (fun d=>.inl ((ι d).1,CoalitionLocalGadget.corner (ι d).2))
      (fun d=>.inl ((ι d).1,CoalitionLocalGadget.corner (portNext (ι d).2))))

theorem corner_next (p : Fin 3) :
    CoalitionLocalGadget.corner (CoalitionLocalGadget.nextCorner p)=CoalitionLocalGadget.corner (portNext p) := by
  fin_cases p <;> rfl

theorem label_cut (ι : Incidence N M) (r : Nat) (hr : 0<r) (q : CountingCoarseBoundary.Cut N M) :
    label ι r hr (enumeration N M r hr q).val=roleLabel ι r q := by
  rcases q with ⟨v,p⟩|⟨e,s⟩|⟨e,s⟩
  · change Sum.inl (v,CountingWheelGraph.vertexLabel (CountingWheelCuts.cut p))=_
    rw [CountingWheelCuts.cut_label]; rfl
  · fin_cases s
    all_goals change longMap ι r e (CountingLongEdgeLabels.label r hr (CountingLongEdgePorts.front (2*r-1) _))=_
    all_goals rw [CountingLongEdgePorts.front_label]
    all_goals simp [longMap,CountingGlobalGraphCore.wheelPort,CountingGlobalGraphCore.portSide,roleLabel]
  · fin_cases s
    all_goals change longMap ι r e (CountingLongEdgeLabels.label r hr (CountingLongEdgePorts.back (2*r-1) _))=_
    all_goals rw [CountingLongEdgePorts.back_label]
    all_goals simp [longMap,CountingGlobalGraphCore.wheelPort,CountingGlobalGraphCore.portSide,roleLabel,corner_next]

theorem role_splice (ι : Incidence N M) (r : Nat) (q : CountingCoarseBoundary.Cut N M) :
    roleLabel ι r (CountingCoarseBoundary.splice ι q)=roleLabel ι r q := by
  rcases q with q|d|d <;> simp [roleLabel,CountingCoarseBoundary.splice,sourceRotation,shift]

theorem splice_invariant (ι : Incidence N M) (r : Nat) (hr : 0<r) (d : D N M r) :
    label ι r hr (splice ι r hr d)=label ι r hr d := by
  by_cases hd : d∈selected N M r
  · obtain ⟨q,hq⟩ := (enumeration N M r hr).surjective ⟨d,hd⟩
    have he : (enumeration N M r hr q).val=d := congrArg Subtype.val hq
    rw [←he,←splice_selected,selectedSplice_commutes,label_cut,label_cut,role_splice]
  · rw [splice_fixes ι r hr d hd]

theorem invariant (ι : Incidence N M) (r : Nat) (hr : 0<r) (d : D N M r) :
    label ι r hr (rotation ι r hr d)=label ι r hr d := by
  change label ι r hr (baseRotation N M r ((splice ι r hr).symm d))=_
  rw [base_invariant]
  have h := splice_invariant ι r hr ((splice ι r hr).symm d)
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

theorem surjective (ι : Incidence N M) (r : Nat) (hr : 0<r) : Function.Surjective (label ι r hr) := by
  rintro (⟨v,i⟩|⟨e,i⟩|⟨⟨e,s⟩,i⟩)
  · refine ⟨.inl (v,CountingWheelGraph.vertexRep i),?_⟩
    exact congrArg (fun a=>Sum.inl (v,a)) ((show ∀i,CountingWheelGraph.vertexLabel
      (CountingWheelGraph.vertexRep i)=i by decide +kernel) i)
  · obtain ⟨d,hd⟩ := CountingLongEdgeLabels.surjective r hr (.inl i)
    refine ⟨.inr (e,d),?_⟩
    change longMap ι r e (CountingLongEdgeLabels.label r hr d)=_
    rw [hd]; rfl
  · obtain ⟨d,hd⟩ := CountingLongEdgeLabels.surjective r hr (.inr (s,.inr i))
    refine ⟨.inr (e,d),?_⟩
    change longMap ι r e (CountingLongEdgeLabels.label r hr d)=_
    rw [hd]; rfl

theorem card_vertices (N M r : Nat) (hr : 0<r) : Fintype.card (Vertex N M r)=7*N+(24*r+10)*M := by
  simp only [Vertex,CountingGlobalGraphCore.Vertex,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  have h : 12*r-2+2=12*r := by omega
  nlinarith

theorem sameCycle (ι : Incidence N M) (r : Nat) (hr : 0<r) (d e : D N M r) :
    (rotation ι r hr).SameCycle d e ↔ label ι r hr d=label ι r hr e := by
  apply CountingColorMixerLabels.sameCycle_iff _ _ (invariant ι r hr) (surjective ι r hr)
  rw [CountingGlobalRibbonVertices.vertices,card_vertices N M r hr]

#print axioms sameCycle
end CountingGlobalRibbonLabels
