import GluonHardness.SmoothingNetwork
import GluonHardness.CubicGadget
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-! Actual medial wiring and smoothing orbits for a finite dart rotation. -/
noncomputable section
namespace Color.MedialNetwork
open scoped BigOperators
open SmoothingNetwork

abbrev Dart (m : ℕ) := Fin m × Fin 2

/-- The first coordinate is the primal dart, the second distinguishes its
outgoing arc occurrence from its incoming arc occurrence. -/
def localPort : Fin 4 ≃ (Fin 2 × Fin 2) where
  toFun p := ![(0,0),(1,1),(0,1),(1,0)] p
  invFun q := if q.2 = 0 then (if q.1 = 0 then 0 else 3)
    else (if q.1 = 0 then 2 else 1)
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def portSplit (m : ℕ) : (Fin m × Fin 4) ≃ (Dart m × Fin 2) :=
  (Equiv.prodCongr (Equiv.refl _) localPort).trans (Equiv.prodAssoc _ _ _).symm

/-- An arc ending at d is indexed by the preceding dart σ⁻¹(d). -/
def beforeRotate {m : ℕ} (σ : Equiv.Perm (Dart m)) :
    (Dart m × Fin 2) ≃ (Dart m × Fin 2) where
  toFun q := (if q.2 = 0 then q.1 else σ.symm q.1, q.2)
  invFun q := (if q.2 = 0 then q.1 else σ q.1, q.2)
  left_inv q := by rcases q with ⟨d,s⟩; by_cases h : s = 0 <;> simp [h]
  right_inv q := by rcases q with ⟨d,s⟩; by_cases h : s = 0 <;> simp [h]

/-- Explicit closed medial wiring: four ports per primal edge and one wire
per dart. Closedness follows from this actual incidence equivalence. -/
def medialWiring {m : ℕ} (σ : Equiv.Perm (Dart m)) : ClosedFourWiring m (m*2) :=
  ((portSplit m).trans (beforeRotate σ)).trans
    (Equiv.prodCongr finProdFinEquiv (Equiv.refl _))

def arcAt {m : ℕ} (σ : Equiv.Perm (Dart m)) (v : Fin m) (p : Fin 4) : Dart m :=
  ![(v,0),σ.symm (v,1),σ.symm (v,0),(v,1)] p

theorem medial_port {m : ℕ} (σ : Equiv.Perm (Dart m)) (v : Fin m) (p : Fin 4) :
    (medialWiring σ).network.port v p = finProdFinEquiv (arcAt σ v p) := by
  fin_cases p <;> rfl

theorem medial_closed {m : ℕ} (σ : Equiv.Perm (Dart m)) :
    (medialWiring σ).network.IsClosed := (medialWiring σ).network_isClosed

/-- Swap the two darts of precisely the selected primal edges. -/
def edgeSwitch {m : ℕ} (A : Fin m → Bool) : Equiv.Perm (Dart m) where
  toFun d := (d.1, if A d.1 then (Equiv.swap 0 1) d.2 else d.2)
  invFun d := (d.1, if A d.1 then (Equiv.swap 0 1) d.2 else d.2)
  left_inv d := by rcases d with ⟨v,s⟩; cases h : A v <;> simp [h]
  right_inv d := by rcases d with ⟨v,s⟩; cases h : A v <;> simp [h]

/-- The state boundary permutation β_A = σ⁻¹ ∘ τ_A. -/
def boundaryPermutation {m : ℕ} (σ : Equiv.Perm (Dart m)) (A : Fin m → Bool) :
    Equiv.Perm (Dart m) := (edgeSwitch A).trans σ.symm

abbrev BoundaryCycles {m : ℕ} (σ : Equiv.Perm (Dart m)) (A : Fin m → Bool) :=
  Quotient (Equiv.Perm.SameCycle.setoid (boundaryPermutation σ A))

instance {m : ℕ} (σ : Equiv.Perm (Dart m)) (A : Fin m → Bool) :
    Fintype (BoundaryCycles σ A) := Fintype.ofFinite _

/-- This includes singleton cycles of the boundary permutation. -/
def boundaryCycleCount {m : ℕ} (σ : Equiv.Perm (Dart m)) (A : Fin m → Bool) : ℕ :=
  Fintype.card (BoundaryCycles σ A)

theorem pairing_arc_first {m : ℕ} (σ : Equiv.Perm (Dart m)) (A : Fin m → Bool)
    (v : Fin m) (p : Fin 2) :
    arcAt σ v (pairing (A v) p).1 =
      if p = 0 then (v,0) else boundaryPermutation σ A (v,1) := by
  fin_cases p <;> cases h : A v <;>
    simp [pairing, arcAt, boundaryPermutation, edgeSwitch, h]

theorem pairing_arc_second {m : ℕ} (σ : Equiv.Perm (Dart m)) (A : Fin m → Bool)
    (v : Fin m) (p : Fin 2) :
    arcAt σ v (pairing (A v) p).2 =
      if p = 0 then boundaryPermutation σ A (v,0) else (v,1) := by
  fin_cases p <;> cases h : A v <;>
    simp [pairing, arcAt, boundaryPermutation, edgeSwitch, h]

theorem pairing_sameCycle {m : ℕ} (σ : Equiv.Perm (Dart m)) (A : Fin m → Bool)
    (v : Fin m) (p : Fin 2) :
    (boundaryPermutation σ A).SameCycle
      (arcAt σ v (pairing (A v) p).1) (arcAt σ v (pairing (A v) p).2) := by
  rw [pairing_arc_first, pairing_arc_second]
  by_cases h : p = 0
  · simp only [if_pos h]
    exact Equiv.Perm.sameCycle_apply_right.mpr (Equiv.Perm.SameCycle.refl _ _)
  · simp only [if_neg h]
    exact Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl _ _)

theorem wireRelation_sameCycle {m : ℕ} (σ : Equiv.Perm (Dart m)) (A : Fin m → Bool)
    (x y : Fin (m*2)) (h : wireRelation (medialWiring σ).network A x y) :
    (boundaryPermutation σ A).SameCycle (finProdFinEquiv.symm x) (finProdFinEquiv.symm y) := by
  obtain ⟨v,p,rfl,rfl⟩ := h
  simp only [medial_port, Equiv.symm_apply_apply]
  exact pairing_sameCycle σ A v p

def dartComponent {m : ℕ} (σ : Equiv.Perm (Dart m)) (A : Fin m → Bool) (d : Dart m) :
    Components (medialWiring σ).network A := Quot.mk _ (finProdFinEquiv d)

theorem component_pairing {m : ℕ} (σ : Equiv.Perm (Dart m)) (A : Fin m → Bool)
    (v : Fin m) (p : Fin 2) :
    dartComponent σ A (arcAt σ v (pairing (A v) p).1) =
      dartComponent σ A (arcAt σ v (pairing (A v) p).2) :=
  Quot.sound ⟨v,p,medial_port σ v _,medial_port σ v _⟩

theorem component_step {m : ℕ} (σ : Equiv.Perm (Dart m)) (A : Fin m → Bool)
    (d : Dart m) : dartComponent σ A d = dartComponent σ A (boundaryPermutation σ A d) := by
  rcases d with ⟨v,s⟩
  fin_cases s
  · simpa [pairing_arc_first, pairing_arc_second] using component_pairing σ A v 0
  · simpa [pairing_arc_first, pairing_arc_second] using
      (component_pairing σ A v 1).symm

theorem sameCycle_component {m : ℕ} (σ : Equiv.Perm (Dart m)) (A : Fin m → Bool)
    (d d' : Dart m) (h : (boundaryPermutation σ A).SameCycle d d') :
    dartComponent σ A d = dartComponent σ A d' := by
  obtain ⟨n,rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact ih.trans (component_step σ A _)

/-- A concrete equivalence between smoothing components and full permutation
orbits, including fixed darts. Neither the orbit identification nor its
cardinality is assumed. -/
def componentsEquivBoundaryCycles {m : ℕ} (σ : Equiv.Perm (Dart m)) (A : Fin m → Bool) :
    Components (medialWiring σ).network A ≃ BoundaryCycles σ A where
  toFun := Quot.lift (fun x => Quotient.mk _ (finProdFinEquiv.symm x))
    (fun x y h => Quotient.sound (wireRelation_sameCycle σ A x y h))
  invFun := Quotient.lift (dartComponent σ A) (sameCycle_component σ A)
  left_inv q := by
    induction q using Quot.ind with
    | mk x =>
      change Quot.mk _ (finProdFinEquiv (finProdFinEquiv.symm x)) = _
      rw [Equiv.apply_symm_apply]
  right_inv q := by
    induction q using Quotient.ind with
    | _ d =>
      change Quotient.mk _ (finProdFinEquiv.symm (finProdFinEquiv d)) = _
      rw [Equiv.symm_apply_apply]

theorem componentCount_eq_boundaryCycleCount {m : ℕ} (σ : Equiv.Perm (Dart m))
    (A : Fin m → Bool) :
    componentCount (medialWiring σ).network A = boundaryCycleCount σ A :=
  Fintype.card_congr (componentsEquivBoundaryCycles σ A)

/-- Exact circuit-partition state sum for the actual medial tensor network. -/
theorem medial_state_sum {m : ℕ} (σ : Equiv.Perm (Dart m)) :
    (medialWiring σ).network.evaluate (TensorNetwork.ofCurried GadgetSelection.hardTensor) =
      ∑ A : Fin m → Bool, (-1/8 : ℝ)^(cupCount A) * (8 : ℝ)^(boundaryCycleCount σ A) := by
  rw [component_state_sum_explicit]
  simp only [componentCount_eq_boundaryCycleCount]

#print axioms medial_closed
#print axioms componentsEquivBoundaryCycles
#print axioms componentCount_eq_boundaryCycleCount
#print axioms medial_state_sum
end Color.MedialNetwork
