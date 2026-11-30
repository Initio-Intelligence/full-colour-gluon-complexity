import GluonHardness.CountingLongEdgeCuts
import GluonHardness.CountingWheelCuts
import GluonHardness.CountingCoarseBase
import GluonHardness.CountingFirstReturnEmbedding

/-! Explicit embedding of the finite coarse cut roles in the actual wheel and
long-edge dart carrier. Local first-return cycles assemble disjointly. -/
noncomputable section
namespace CountingGlobalRibbonCuts
open Color.MedialNetwork CoalitionRibbonSplice PermutationFirstReturn
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

abbrev D (N M r : Nat) := (Fin N × Dart 55) ⊕ (Fin M × CountingLongEdgeRibbon.D (2*r-1))
instance dartDecidableEq (N M r : Nat) : DecidableEq (D N M r) := Classical.decEq _

abbrev LocalCut (N M : Nat) := (Fin N × Fin 3) ⊕ (Fin M × Fin 4)

def coordinates (N M : Nat) : CountingCoarseBoundary.Cut N M ≃ LocalCut N M where
  toFun := Sum.elim Sum.inl (Sum.elim (fun d=>.inr (d.1,finProdFinEquiv (d.2,(0 : Fin 2))))
    (fun d=>.inr (d.1,finProdFinEquiv (d.2,(1 : Fin 2)))))
  invFun := Sum.elim Sum.inl (fun x=>
    ![.inr (.inl (x.1,0)),.inr (.inr (x.1,0)),.inr (.inl (x.1,1)),.inr (.inr (x.1,1))] x.2)
  left_inv := by
    rintro (⟨v,p⟩|⟨e,s⟩|⟨e,s⟩)
    · rfl
    · fin_cases s <;> rfl
    · fin_cases s <;> rfl
  right_inv := by
    rintro (⟨v,p⟩|⟨e,i⟩)
    · rfl
    · fin_cases i <;> rfl

def localMap (N M r : Nat) : LocalCut N M → D N M r
  | .inl (v,p) => .inl (v,CountingWheelCuts.cut p)
  | .inr (e,i) => .inr (e,CountingLongEdgePorts.cut (2*r-1) i)

theorem localMap_injective (N M r : Nat) (hr : 0<r) : Function.Injective (localMap N M r) := by
  rintro (⟨v,p⟩|⟨e,i⟩) (⟨w,q⟩|⟨f,j⟩) he
  · have hh := Sum.inl.inj he
    have hv : v=w := congrArg Prod.fst hh
    have hp : p=q := CountingWheelCuts.cut_injective (congrArg Prod.snd hh)
    exact congrArg Sum.inl (Prod.ext hv hp)
  · cases he
  · cases he
  · have hh := Sum.inr.inj he
    have he : e=f := congrArg Prod.fst hh
    have hi : i=j := CountingLongEdgePorts.cut_injective r hr (congrArg Prod.snd hh)
    exact congrArg Sum.inr (Prod.ext he hi)

def selected (N M r : Nat) : Finset (D N M r) := Finset.univ.image (localMap N M r)

def localEnumeration (N M r : Nat) (hr : 0<r) : LocalCut N M ≃ selected N M r :=
  Equiv.ofBijective (fun q=>⟨localMap N M r q,by simp [selected]⟩) ⟨by
    intro q p h
    exact localMap_injective N M r hr (congrArg Subtype.val h),by
    rintro ⟨d,hd⟩
    obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hd
    exact ⟨q,rfl⟩⟩

def enumeration (N M r : Nat) (hr : 0<r) : CountingCoarseBoundary.Cut N M ≃ selected N M r :=
  (coordinates N M).trans (localEnumeration N M r hr)

@[simp] theorem localEnumeration_val (N M r : Nat) (hr : 0<r) (q : LocalCut N M) :
    (localEnumeration N M r hr q).val=localMap N M r q := rfl

def baseRotation (N M r : Nat) : Equiv.Perm (D N M r) :=
  Equiv.sumCongr (Equiv.prodCongr (Equiv.refl _) CountingWheelGraph.rotation)
    (Equiv.prodCongr (Equiv.refl _) (CountingLongEdgePorts.baseRotation (2*r-1)))

def flip (N M r : Nat) : Equiv.Perm (D N M r) :=
  Equiv.sumCongr (Equiv.prodCongr (Equiv.refl _) (edgeSwitch (fun _=>true)))
    (Equiv.prodCongr (Equiv.refl _) (CountingLongEdgeRibbon.flip (2*r-1)))

def baseFace (N M r : Nat) : Equiv.Perm (D N M r) :=
  Equiv.sumCongr (Equiv.prodCongr (Equiv.refl _) CountingWheelCuts.face)
    (Equiv.prodCongr (Equiv.refl _) (CountingLongEdgePorts.baseFace (2*r-1)))

theorem base_boundary (N M r : Nat) : (baseRotation N M r)⁻¹*flip N M r=baseFace N M r := by
  ext d
  rcases d with ⟨v,d⟩|⟨e,d⟩
  · change Sum.inl (v,CountingWheelGraph.rotation.symm (edgeSwitch (fun _=>true) d))=
      Sum.inl (v,CountingWheelCuts.face d)
    simp only [CountingWheelCuts.face,boundaryPermutation,Equiv.trans_apply,edgeSwitch_full]
  · rfl

theorem wheel_mem (N M r : Nat) (v : Fin N) (d : Dart 55) :
    (Sum.inl (v,d) : D N M r)∈selected N M r ↔ d∈CountingWheelCuts.cuts := by
  simp only [selected,CountingWheelCuts.cuts,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨q,hq⟩
    rcases q with ⟨w,p⟩|⟨e,i⟩
    · exact ⟨p,congrArg Prod.snd (Sum.inl.inj hq)⟩
    · cases hq
  · rintro ⟨p,hp⟩
    exact ⟨.inl (v,p),congrArg (fun d=>Sum.inl (v,d)) hp⟩

theorem edge_mem (N M r : Nat) (e : Fin M) (d : CountingLongEdgeRibbon.D (2*r-1)) :
    (Sum.inr (e,d) : D N M r)∈selected N M r ↔ d∈CountingLongEdgeCuts.cuts r := by
  simp only [selected,CountingLongEdgeCuts.cuts,CountingFourCuts.cuts,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨q,hq⟩
    rcases q with ⟨v,p⟩|⟨f,i⟩
    · cases hq
    · exact ⟨i,congrArg Prod.snd (Sum.inr.inj hq)⟩
  · rintro ⟨i,hi⟩
    exact ⟨.inr (e,i),congrArg (fun d=>Sum.inr (e,d)) hi⟩

theorem restrict_wheel (N M r : Nat) (hr : 0<r) (v : Fin N) (p : Fin 3) :
    restrict (baseFace N M r) (selected N M r) (localEnumeration N M r hr (.inl (v,p)))=
      localEnumeration N M r hr (.inl (v,portNext.symm p)) := by
  have h := CountingFirstReturnEmbedding.restrict_map CountingWheelCuts.face (baseFace N M r)
    (fun d=>Sum.inl (v,d)) (fun _=>rfl) CountingWheelCuts.cuts (selected N M r)
    (wheel_mem N M r v) (CountingWheelCuts.enumeration p)
  rw [CountingWheelCuts.restrict_cut] at h
  exact h

theorem restrict_edge (N M r : Nat) (hr : 0<r) (e : Fin M) (i : Fin 4) :
    restrict (baseFace N M r) (selected N M r) (localEnumeration N M r hr (.inr (e,i)))=
      localEnumeration N M r hr (.inr (e,CountingFourCuts.cycle i)) := by
  have h := CountingFirstReturnEmbedding.restrict_map (CountingLongEdgePorts.baseFace (2*r-1)) (baseFace N M r)
    (fun d=>Sum.inr (e,d)) (fun _=>rfl) (CountingLongEdgeCuts.cuts r) (selected N M r)
    (edge_mem N M r e) (CountingLongEdgeCuts.enumeration r hr i)
  rw [CountingLongEdgeCuts.restrict_cut] at h
  exact h

theorem restrict_base (N M r : Nat) (hr : 0<r) (q : CountingCoarseBoundary.Cut N M) :
    restrict (baseFace N M r) (selected N M r) (enumeration N M r hr q)=
      enumeration N M r hr (CountingCoarseBoundary.base N M q) := by
  rcases q with ⟨v,p⟩|⟨e,s⟩|⟨e,s⟩
  · exact restrict_wheel N M r hr v p
  · fin_cases s <;> exact restrict_edge N M r hr e _
  · fin_cases s <;> exact restrict_edge N M r hr e _

#print axioms restrict_base
end CountingGlobalRibbonCuts
