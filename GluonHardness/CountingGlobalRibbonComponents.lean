import GluonHardness.CountingGlobalRibbonLabels
import GluonHardness.CoalitionRibbonTransport

/-! Local connectivity survives the actual splice, and every global component
is reached from a component of the supplied cubic incidence rotation. -/
noncomputable section
namespace CountingGlobalRibbonComponents
open CountingGlobalRibbonCuts CountingGlobalRibbonSplice CountingGlobalRibbonLabels
open CoalitionRibbonSplice CombinatorialMap.EdgeInsertion Color.MedialNetwork Color.RibbonEuler
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

abbrev Components (ι : Incidence N M) (r : Nat) (hr : 0<r) :=
  PairComponents (rotation ι r hr) (flip N M r)
def mk (ι : Incidence N M) (r : Nat) (hr : 0<r) (d : D N M r) : Components ι r hr :=
  pairMk (rotation ι r hr) (flip N M r) d

theorem pair_sameCycle {A : Type*} [Finite A] (σ τ : Equiv.Perm A) {d e : A}
    (h : σ.SameCycle d e) : pairMk σ τ d=pairMk σ τ e := by
  obtain ⟨n,rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ',Equiv.Perm.mul_apply]; exact ih.trans (pair_rotation σ τ _)

theorem equal_labels (ι : Incidence N M) (r : Nat) (hr : 0<r) {d e : D N M r}
    (h : label ι r hr d=label ι r hr e) : mk ι r hr d=mk ι r hr e :=
  pair_sameCycle _ _ ((sameCycle ι r hr d e).mpr h)

theorem base_step (ι : Incidence N M) (r : Nat) (hr : 0<r) (d : D N M r) :
    mk ι r hr d=mk ι r hr (baseRotation N M r d) :=
  equal_labels ι r hr (base_invariant ι r hr d).symm

theorem constant_connected {A B : Type*} [Fintype A] (σ τ : Equiv.Perm A)
    (hc : Fintype.card (PairComponents σ τ)=1) (f : A → B)
    (hσ : ∀d,f d=f (σ d)) (hτ : ∀d,f d=f (τ d)) (d e : A) : f d=f e := by
  let g : PairComponents σ τ → B := Quot.lift f (by
    intro x y h
    rcases h with rfl|rfl
    · exact hσ x
    · exact hτ x)
  haveI : Subsingleton (PairComponents σ τ) := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  exact congrArg g (Subsingleton.elim (pairMk σ τ d) (pairMk σ τ e))

theorem wheel_component (ι : Incidence N M) (r : Nat) (hr : 0<r) (v : Fin N)
    (d e : Color.MedialNetwork.Dart 55) : mk ι r hr (.inl (v,d))=mk ι r hr (.inl (v,e)) := by
  apply constant_connected CountingWheelGraph.rotation (edgeSwitch (fun _=>true))
    (f:=fun d=>mk ι r hr (.inl (v,d)))
  · exact (Fintype.card_congr (standardComponents CountingWheelGraph.rotation)).trans CountingWheelGraph.connected
  · intro d; exact base_step ι r hr (.inl (v,d))
  · intro d; exact pair_edge (rotation ι r hr) (flip N M r) (.inl (v,d))

theorem edge_component (ι : Incidence N M) (r : Nat) (hr : 0<r) (e : Fin M)
    (d f : CountingLongEdgeRibbon.D (2*r-1)) : mk ι r hr (.inr (e,d))=mk ι r hr (.inr (e,f)) := by
  apply constant_connected (CountingLongEdgePorts.baseRotation (2*r-1)) (CountingLongEdgeRibbon.flip (2*r-1))
    (f:=fun d=>mk ι r hr (.inr (e,d)))
  · exact (Fintype.card_congr (CountingRibbonMirror.pairInverse (CountingLongEdgeRibbon.rotation (2*r-1))
      (CountingLongEdgeRibbon.flip (2*r-1)))).symm.trans (CountingLongEdgeRibbon.connected (2*r-1))
  · intro d; exact base_step ι r hr (.inr (e,d))
  · intro d; exact pair_edge (rotation ι r hr) (flip N M r) (.inr (e,d))

def wheelRep (v : Fin N) : D N M r := .inl (v,CountingWheelGraph.vertexRep 0)
def edgeRep (e : Fin M) : D N M r := .inr (e,.inl (.inl (0,0)))

theorem front_to_wheel (ι : Incidence N M) (r : Nat) (hr : 0<r) (d : Color.MedialNetwork.Dart M) :
    mk ι r hr (.inr (d.1,CountingLongEdgePorts.front (2*r-1) d.2))=
      mk ι r hr (wheelRep (ι d).1) := by
  have h := equal_labels ι r hr (d:=(enumeration N M r hr (.inr (.inl d))).val)
    (e:=(enumeration N M r hr (.inl (ι d))).val) (by rw [label_cut,label_cut]; rfl)
  have he : (enumeration N M r hr (.inr (.inl d))).val=
      .inr (d.1,CountingLongEdgePorts.front (2*r-1) d.2) := by
    rcases d with ⟨e,s⟩; fin_cases s <;> rfl
  rw [he] at h
  exact h.trans (wheel_component ι r hr _ _ _)

theorem edge_to_wheel (ι : Incidence N M) (r : Nat) (hr : 0<r) (d : Color.MedialNetwork.Dart M) :
    mk ι r hr (edgeRep d.1)=mk ι r hr (wheelRep (ι d).1) :=
  (edge_component ι r hr d.1 _ _).trans (front_to_wheel ι r hr d)

def sourceMap (ι : Incidence N M) (r : Nat) (hr : 0<r) :
    PairComponents (sourceRotation ι) (edgeSwitch (fun _=>true)) → Components ι r hr :=
  Quot.lift (fun d=>mk ι r hr (wheelRep (ι d).1)) (by
    intro x y h
    rcases h with rfl|rfl
    · simp [sourceRotation,shift]
    · exact (edge_to_wheel ι r hr x).symm.trans (edge_to_wheel ι r hr (edgeSwitch (fun _=>true) x)))

theorem sourceMap_surjective (ι : Incidence N M) (r : Nat) (hr : 0<r) :
    Function.Surjective (sourceMap ι r hr) := by
  intro q
  induction q using Quot.ind with
  | mk d =>
    rcases d with ⟨v,d⟩|⟨e,d⟩
    · refine ⟨pairMk _ _ (ι.symm (v,0)),?_⟩
      change mk ι r hr (wheelRep (ι (ι.symm (v,0))).1)=_
      rw [Equiv.apply_symm_apply]
      exact wheel_component ι r hr v _ _
    · refine ⟨pairMk _ _ (e,0),?_⟩
      exact (edge_to_wheel ι r hr (e,0)).symm.trans (edge_component ι r hr e _ _)

theorem component_count_le (ι : Incidence N M) (r : Nat) (hr : 0<r) :
    Fintype.card (Components ι r hr)≤componentCount (sourceRotation ι) Finset.univ := by
  exact (Fintype.card_le_of_surjective (sourceMap ι r hr) (sourceMap_surjective ι r hr)).trans_eq
    (Fintype.card_congr (standardComponents (sourceRotation ι)))

#print axioms component_count_le
end CountingGlobalRibbonComponents
