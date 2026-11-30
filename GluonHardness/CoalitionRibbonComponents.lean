import GluonHardness.CoalitionRibbonTransport

/-! Local connectivity survives the corner splice. -/
noncomputable section
namespace CoalitionRibbonSplice
open Color.MedialNetwork Color.RibbonEuler CombinatorialMap.EdgeInsertion
set_option maxRecDepth 100000
set_option maxHeartbeats 0

abbrev GlobalComponents {N M : Nat} (ι : Incidence N M) :=
  PairComponents (rotation ι) (edgeFlip N M)
def globalMk {N M : Nat} (ι : Incidence N M) (d : ExpandedDart N M) : GlobalComponents ι :=
  pairMk (rotation ι) (edgeFlip N M) d

theorem constant_of_parent {D V : Type*} (parent : D → D) (root : D) (distance : D → Nat)
    (hreach : ∀ d,(parent^[distance d]) d=root) (f : D → V)
    (hstep : ∀ d,f d=f (parent d)) (d : D) : f d=f root := by
  have h : ∀ k d,f d=f ((parent^[k]) d) := by
    intro k
    induction k with
    | zero => intro d; rfl
    | succ k ih =>
      intro d
      rw [Function.iterate_succ_apply]
      exact (hstep d).trans (ih (parent d))
  simpa only [hreach] using h (distance d) d

def wheelParent : Fin 26 → Fin 26 := ![0,0,0,2,2,4,4,6,10,8,24,10,1,12,3,14,5,16,7,9,9,11,23,25,0,1]
def wheelConnectDistance : Fin 26 → Nat := ![0,1,1,2,2,3,3,4,3,4,2,3,2,3,3,4,4,5,5,5,5,4,4,3,1,2]
theorem wheelParent_reach : ∀ i,(wheelParent^[wheelConnectDistance i]) i=0 := by decide +kernel
theorem wheelParent_step : ∀ i,
    wheelParent i=i ∨
    (wheelRole i=none ∧ wheelParent i=wheelPermutation i) ∨
    (wheelRole (wheelParent i)=none ∧ i=wheelPermutation (wheelParent i)) ∨
    wheelParent i=pairFlip 13 i := by decide +kernel

theorem wheel_uncut {N M : Nat} (ι : Incidence N M) (v : Fin N)
    (i : Fin 26) (hi : wheelRole i=none) :
    rotation ι (Sum.inl (v,i))=Sum.inl (v,wheelPermutation i) := by
  change baseRotation N M (splice ι (Sum.inl (v,i)))=_
  simp only [splice,hi]
  rfl

theorem wheel_component {N M : Nat} (ι : Incidence N M) (v : Fin N) (i : Fin 26) :
    globalMk ι (Sum.inl (v,i))=globalMk ι (Sum.inl (v,0)) := by
  refine constant_of_parent wheelParent 0 wheelConnectDistance wheelParent_reach
    (fun j => globalMk ι (Sum.inl (v,j))) ?_ i
  intro j
  rcases wheelParent_step j with h | ⟨hn,h⟩ | ⟨hn,h⟩ | h
  · rw [h]
  · have hh := pair_rotation (rotation ι) (edgeFlip N M) (Sum.inl (v,j))
    change globalMk ι (Sum.inl (v,j))=globalMk ι (rotation ι (Sum.inl (v,j))) at hh
    rw [wheel_uncut ι v j hn] at hh
    simpa only [h] using hh
  · have hh := pair_rotation (rotation ι) (edgeFlip N M) (Sum.inl (v,wheelParent j))
    change globalMk ι (Sum.inl (v,wheelParent j))=globalMk ι (rotation ι (Sum.inl (v,wheelParent j))) at hh
    rw [wheel_uncut ι v (wheelParent j) hn,← h] at hh
    exact hh.symm
  · simpa [h,globalMk,GlobalComponents,edgeFlip] using pair_edge (rotation ι) (edgeFlip N M) (Sum.inl (v,j))

def chainParent : Fin 74 → Fin 74 := ![0,0,1,2,13,6,7,12,6,8,24,25,0,12,2,14,15,16,7,18,14,20,0,1,9,17,10,11,40,28,31,32,33,44,32,45,35,43,33,38,46,40,41,47,19,44,21,46,70,71,62,50,53,54,55,66,54,67,72,73,55,60,68,62,63,69,45,66,47,68,36,37,57,65]
def chainConnectDistance : Fin 74 → Nat := ![0,1,2,3,3,4,3,2,4,5,7,8,1,2,3,4,5,6,3,4,4,5,1,2,6,7,8,9,8,9,9,8,7,6,8,7,8,9,7,8,7,8,9,8,5,6,6,7,10,11,10,11,11,10,9,8,10,9,11,12,9,10,9,10,11,10,7,8,8,9,9,10,10,11]
theorem chainParent_reach : ∀ i,(chainParent^[chainConnectDistance i]) i=0 := by decide +kernel
theorem chainParent_step : ∀ i,
    chainParent i=i ∨
    (chainRole i=none ∧ chainParent i=reversedChainPermutation i) ∨
    (chainRole (chainParent i)=none ∧ i=reversedChainPermutation (chainParent i)) ∨
    chainParent i=pairFlip 37 i := by decide +kernel

theorem chain_uncut {N M : Nat} (ι : Incidence N M) (v : Fin M)
    (i : Fin 74) (hi : chainRole i=none) :
    rotation ι (Sum.inr (v,i))=Sum.inr (v,reversedChainPermutation i) := by
  change baseRotation N M (splice ι (Sum.inr (v,i)))=_
  simp only [splice,hi]
  rfl

theorem chain_component {N M : Nat} (ι : Incidence N M) (v : Fin M) (i : Fin 74) :
    globalMk ι (Sum.inr (v,i))=globalMk ι (Sum.inr (v,0)) := by
  refine constant_of_parent chainParent 0 chainConnectDistance chainParent_reach
    (fun j => globalMk ι (Sum.inr (v,j))) ?_ i
  intro j
  rcases chainParent_step j with h | ⟨hn,h⟩ | ⟨hn,h⟩ | h
  · rw [h]
  · have hh := pair_rotation (rotation ι) (edgeFlip N M) (Sum.inr (v,j))
    change globalMk ι (Sum.inr (v,j))=globalMk ι (rotation ι (Sum.inr (v,j))) at hh
    rw [chain_uncut ι v j hn] at hh
    simpa only [h] using hh
  · have hh := pair_rotation (rotation ι) (edgeFlip N M) (Sum.inr (v,chainParent j))
    change globalMk ι (Sum.inr (v,chainParent j))=globalMk ι (rotation ι (Sum.inr (v,chainParent j))) at hh
    rw [chain_uncut ι v (chainParent j) hn,← h] at hh
    exact hh.symm
  · simpa [h,globalMk,GlobalComponents,edgeFlip] using pair_edge (rotation ι) (edgeFlip N M) (Sum.inr (v,j))

theorem front_to_wheel {N M : Nat} (ι : Incidence N M) (d : Dart M) :
    globalMk ι (front d)=globalMk ι (Sum.inl ((ι d).1,0)) := by
  have h := pair_rotation (rotation ι) (edgeFlip N M) (front d)
  change globalMk ι (front d)=globalMk ι (baseRotation N M (splice ι (front d))) at h
  rw [splice_front] at h
  change globalMk ι (front d)=globalMk ι
    (Sum.inl ((ι d).1,wheelPermutation (wheelCode (ι d).2))) at h
  exact h.trans (wheel_component ι _ _)

theorem chain_to_wheel {N M : Nat} (ι : Incidence N M) (d : Dart M) :
    globalMk ι (Sum.inr (d.1,0))=globalMk ι (Sum.inl ((ι d).1,0)) :=
  (chain_component ι d.1 (frontCode d.2)).symm.trans (front_to_wheel ι d)

def sourceComponentMap {N M : Nat} (ι : Incidence N M) :
    PairComponents (sourceRotation ι) (edgeSwitch (fun _ => true)) → GlobalComponents ι :=
  Quot.lift (fun d => globalMk ι (Sum.inl ((ι d).1,0))) (by
    intro x y h
    rcases h with rfl | rfl
    · simp [sourceRotation,shift]
    · exact (chain_to_wheel ι x).symm.trans (chain_to_wheel ι (edgeSwitch (fun _ => true) x)))

theorem sourceComponentMap_surjective {N M : Nat} (ι : Incidence N M) :
    Function.Surjective (sourceComponentMap ι) := by
  intro q
  induction q using Quot.ind with
  | mk d =>
    rcases d with ⟨v,i⟩ | ⟨e,i⟩
    · refine ⟨pairMk _ _ (ι.symm (v,0)),?_⟩
      change globalMk ι (Sum.inl ((ι (ι.symm (v,0))).1,0))=globalMk ι (Sum.inl (v,i))
      rw [Equiv.apply_symm_apply]
      exact (wheel_component ι v i).symm
    · refine ⟨pairMk _ _ (e,0),?_⟩
      change globalMk ι (Sum.inl ((ι (e,0)).1,0))=globalMk ι (Sum.inr (e,i))
      exact (chain_to_wheel ι (e,0)).symm.trans (chain_component ι e i).symm

theorem component_count_le {N M : Nat} (ι : Incidence N M) :
    Fintype.card (GlobalComponents ι) ≤ componentCount (sourceRotation ι) Finset.univ := by
  have h := Fintype.card_le_of_surjective (sourceComponentMap ι) (sourceComponentMap_surjective ι)
  have he := Fintype.card_congr (standardComponents (sourceRotation ι))
  change Fintype.card (GlobalComponents ι) ≤ Fintype.card (Components (sourceRotation ι) Finset.univ)
  exact h.trans_eq he

#print axioms wheel_component
#print axioms chain_component
#print axioms sourceComponentMap_surjective
#print axioms component_count_le
end CoalitionRibbonSplice
