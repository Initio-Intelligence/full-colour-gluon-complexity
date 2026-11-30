import GluonHardness.PermutationFirstReturnBoundary
import GluonHardness.PermutationFirstReturnComponents
import GluonHardness.PermutationInactiveCycles

noncomputable section
namespace PermutationFirstReturn
open Equiv CoalitionRibbonSplice CombinatorialMap.EdgeInsertion
variable {α : Type*} [Fintype α] [DecidableEq α]

omit [DecidableEq α] in
theorem boundary_inactive_count (σ τ : Perm α) (S : Finset α)
    (hfix : ∀ x,x∉S → τ x=x) :
    Fintype.card (Inactive (τ.trans σ.symm) S)=Fintype.card (Inactive σ S) := by
  have he := inactiveEquiv σ.symm (τ.trans σ.symm) S (by
    intro x hx
    simp only [Equiv.trans_apply,hfix x hx])
  exact Fintype.card_congr (he.symm.trans (inactiveInverseEquiv σ S))

theorem boundary_cycle_count (σ τ : Perm α) (S : Finset α) (τS : Perm S)
    (hτ : ∀ x : S,(τS x).val=τ x.val) (hfix : ∀ x,x∉S → τ x=x) :
    orbitCount (τ.trans σ.symm)=orbitCount (τS.trans (restrict σ S).symm)+Fintype.card (Inactive σ S) := by
  rw [cycle_count (τ.trans σ.symm) S,restrict_boundary σ τ S τS hτ hfix,
    boundary_inactive_count σ τ S hfix]

/-- Removing omitted darts cancels exactly the same isolated-vertex count
from vertices, faces, and components. No genus-zero premise is built into the
first-return permutation. -/
theorem euler_restriction (σ τ : Perm α) (S : Finset α) (τS : Perm S) (edges : Nat)
    (hτ : ∀ x : S,(τS x).val=τ x.val) (hfix : ∀ x,x∉S → τ x=x)
    (he : (orbitCount σ : Int)-edges+orbitCount (τ.trans σ.symm)=
      2*Fintype.card (PairComponents σ τ)) :
    (orbitCount (restrict σ S) : Int)-edges+orbitCount (τS.trans (restrict σ S).symm)=
      2*Fintype.card (PairComponents (restrict σ S) τS) := by
  rw [cycle_count σ S,boundary_cycle_count σ τ S τS hτ hfix,
    component_count σ τ S τS hτ hfix] at he
  push_cast at he
  omega

#print axioms boundary_cycle_count
#print axioms euler_restriction
end PermutationFirstReturn
