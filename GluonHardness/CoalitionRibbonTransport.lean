import GluonHardness.CoalitionRibbonFaceCount
import GluonHardness.PermutationPairTransport

/-! Quotient transport for actual rotation/edge pairs. -/
noncomputable section
namespace CoalitionRibbonSplice
open Color.MedialNetwork Color.RibbonEuler CombinatorialMap.EdgeInsertion

theorem edgeSwitch_full (m : Nat) : edgeSwitch (selected (Finset.univ : Finset (Fin m)))=
    edgeSwitch (fun _ : Fin m => true) := by
  apply Equiv.ext
  rintro ⟨e,s⟩
  simp [edgeSwitch,selected]

def standardComponents {m : Nat} (σ : Equiv.Perm (Dart m)) :
    PairComponents σ (edgeSwitch (fun _ => true)) ≃ Components σ Finset.univ where
  toFun := Quot.lift (componentMk σ Finset.univ) (by
    intro x y h
    try dsimp only
    rcases h with rfl | rfl
    · exact component_rotation _ _ _
    · simpa only [edgeSwitch_full] using component_edgeSwitch σ Finset.univ x)
  invFun := Quot.lift (pairMk σ (edgeSwitch (fun _ => true))) (by
    intro x y h
    try dsimp only
    rcases h with rfl | ⟨i,_,rfl,rfl⟩
    · exact pair_rotation _ _ _
    · simpa [edgeSwitch] using pair_edge σ (edgeSwitch (fun _ => true)) (i,0))
  left_inv q := by induction q using Quot.ind with | mk d => rfl
  right_inv q := by induction q using Quot.ind with | mk d => rfl

def localSplit (a b : Nat) : (Fin a × Fin (b*2)) ≃ ((Fin a × Fin b) × Fin 2) :=
  (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv.symm).trans (Equiv.prodAssoc _ _ _).symm

def edgeEnumeration (N M : Nat) : ((Fin N × Fin 13) ⊕ (Fin M × Fin 37)) ≃ Fin (N*13+M*37) :=
  (Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv

def dartEnumeration (N M : Nat) : ExpandedDart N M ≃ Dart (N*13+M*37) :=
  ((Equiv.sumCongr (localSplit N 13) (localSplit M 37)).trans
    (Equiv.sumProdDistrib (Fin N × Fin 13) (Fin M × Fin 37) (Fin 2)).symm).trans
      (Equiv.prodCongr (edgeEnumeration N M) (Equiv.refl _))

theorem localSplit_flip (a b : Nat) (v : Fin a) (i : Fin (b*2)) :
    localSplit a b (v,pairFlip b i)=
      ((localSplit a b (v,i)).1,(Equiv.swap 0 1) (localSplit a b (v,i)).2) := by
  change ((v,(finProdFinEquiv.symm (finProdFinEquiv (edgeSwitch (fun _ => true) (finProdFinEquiv.symm i)))).1),
    (finProdFinEquiv.symm (finProdFinEquiv (edgeSwitch (fun _ => true) (finProdFinEquiv.symm i)))).2)=_
  rw [Equiv.symm_apply_apply]
  rfl

theorem dartEnumeration_flip {N M : Nat} (d : ExpandedDart N M) :
    dartEnumeration N M (edgeFlip N M d)=edgeSwitch (fun _ => true) (dartEnumeration N M d) := by
  rcases d with ⟨v,i⟩ | ⟨e,i⟩
  · change (Equiv.prodCongr (edgeEnumeration N M) (Equiv.refl _))
        ((Equiv.sumProdDistrib (Fin N × Fin 13) (Fin M × Fin 37) (Fin 2)).symm
          (Sum.inl (localSplit N 13 (v,pairFlip 13 i))))=_
    rw [localSplit_flip]
    rfl
  · change (Equiv.prodCongr (edgeEnumeration N M) (Equiv.refl _))
        ((Equiv.sumProdDistrib (Fin N × Fin 13) (Fin M × Fin 37) (Fin 2)).symm
          (Sum.inr (localSplit M 37 (e,pairFlip 37 i))))=_
    rw [localSplit_flip]
    rfl

def standardRotation {N M : Nat} (ι : Incidence N M) : Equiv.Perm (Dart (N*13+M*37)) :=
  ((dartEnumeration N M).symm.trans (rotation ι)).trans (dartEnumeration N M)

theorem dartEnumeration_rotation {N M : Nat} (ι : Incidence N M) (d : ExpandedDart N M) :
    dartEnumeration N M (rotation ι d)=standardRotation ι (dartEnumeration N M d) := by
  simp [standardRotation]

theorem dartEnumeration_boundary {N M : Nat} (ι : Incidence N M) (d : ExpandedDart N M) :
    dartEnumeration N M (boundary ι d)=
      boundaryPermutation (standardRotation ι) (selected Finset.univ) (dartEnumeration N M d) := by
  change dartEnumeration N M ((rotation ι).symm (edgeFlip N M d)) =
    dartEnumeration N M ((rotation ι).symm ((dartEnumeration N M).symm
      (edgeSwitch (selected Finset.univ) (dartEnumeration N M d))))
  rw [edgeSwitch_full, ← dartEnumeration_flip, Equiv.symm_apply_apply]

#print axioms dartEnumeration_flip
#print axioms dartEnumeration_boundary

#print axioms cycleTransport
#print axioms pairTransport
#print axioms standardComponents
end CoalitionRibbonSplice
