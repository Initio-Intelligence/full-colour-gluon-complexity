import GluonHardness.PermutationPairTransport
import GluonHardness.ClauseRibbonOrbit

/-! Reversing every local vertex rotation preserves vertices, faces and
components; the edge involution reverses the boundary walk. -/
noncomputable section
namespace CountingRibbonMirror
open CoalitionRibbonSplice CombinatorialMap.EdgeInsertion SourceCountingReduction.ClauseRibbon
variable {D : Type*} [Fintype D] [DecidableEq D]

def cycleInverse (σ : Equiv.Perm D) : Cycles σ⁻¹ ≃ Cycles σ where
  toFun := Quotient.map id (fun _ _ h=>h.of_inv)
  invFun := Quotient.map id (fun _ _ h=>h.inv)
  left_inv x := by induction x using Quotient.ind with | _ x => rfl
  right_inv x := by induction x using Quotient.ind with | _ x => rfl

theorem orbitCount_inverse (σ : Equiv.Perm D) : orbitCount σ⁻¹=orbitCount σ :=
  Fintype.card_congr (cycleInverse σ)

def pairInverse (σ τ : Equiv.Perm D) : PairComponents σ τ ≃ PairComponents σ⁻¹ τ where
  toFun := Quot.lift (pairMk σ⁻¹ τ) (by
    intro x y h
    rcases h with rfl|rfl
    · have hh := pair_rotation σ⁻¹ τ (σ x)
      change pairMk σ⁻¹ τ (σ x)=pairMk σ⁻¹ τ (σ.symm (σ x)) at hh
      simpa only [Equiv.symm_apply_apply] using hh.symm
    · exact pair_edge σ⁻¹ τ x)
  invFun := Quot.lift (pairMk σ τ) (by
    intro x y h
    rcases h with rfl|rfl
    · change pairMk σ τ x=pairMk σ τ (σ.symm x)
      have hh := pair_rotation σ τ (σ.symm x)
      simpa only [Equiv.apply_symm_apply] using hh.symm
    · exact pair_edge σ τ x)
  left_inv x := by induction x using Quot.ind with | _ x => rfl
  right_inv x := by induction x using Quot.ind with | _ x => rfl

theorem involution_inverse (τ : Equiv.Perm D) (hτ : Function.Involutive τ) : τ⁻¹=τ := by
  ext x
  apply τ.injective
  change τ (τ.symm x)=τ (τ x)
  rw [Equiv.apply_symm_apply,hτ]

theorem face_commutes (σ τ : Equiv.Perm D) (hτ : Function.Involutive τ) (x : D) :
    τ ((σ⁻¹*τ) x)=((σ*τ)⁻¹) (τ x) := by
  rw [mul_inv_rev,involution_inverse τ hτ]
  rfl

def faceMirror (σ τ : Equiv.Perm D) (hτ : Function.Involutive τ) :
    Cycles (σ⁻¹*τ) ≃ Cycles (σ*τ) :=
  (cycleTransport τ (σ⁻¹*τ) ((σ*τ)⁻¹) (face_commutes σ τ hτ)).trans (cycleInverse (σ*τ))

theorem face_count (σ τ : Equiv.Perm D) (hτ : Function.Involutive τ) :
    orbitCount (σ*τ)=orbitCount (σ⁻¹*τ) := (Fintype.card_congr (faceMirror σ τ hτ)).symm

theorem face_sameCycle (σ τ : Equiv.Perm D) (hτ : Function.Involutive τ) (x y : D) :
    (σ⁻¹*τ).SameCycle x y ↔ (σ*τ).SameCycle (τ x) (τ y) := by
  exact (sameCycle_transport τ _ _ (face_commutes σ τ hτ) x y).trans Equiv.Perm.sameCycle_inv

#print axioms face_count
#print axioms pairInverse
end CountingRibbonMirror
