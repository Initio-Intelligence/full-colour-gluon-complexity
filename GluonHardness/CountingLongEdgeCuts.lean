import GluonHardness.CountingLongEdgePorts
import GluonHardness.CountingFourCuts

/-! Exact first-return cycle of the long-edge patch's four outer cut roles. -/
noncomputable section
namespace CountingLongEdgeCuts
open CountingLongEdgePorts PermutationFirstReturn
set_option backward.isDefEq.respectTransparency false

def cuts (r : Nat) : Finset (CountingLongEdgeRibbon.D (2*r-1)) := CountingFourCuts.cuts (cut (2*r-1))

def enumeration (r : Nat) (hr : 0<r) : Fin 4 ≃ cuts r :=
  CountingFourCuts.enumeration (cut (2*r-1)) (cut_injective r hr)

theorem numbered_cycle (r : Nat) (hr : 0<r) :
    CountingFourCuts.numbered (baseFace (2*r-1)) (cut (2*r-1)) (cut_injective r hr)=CountingFourCuts.cycle :=
  CountingFourCuts.numbered_cycle _ _ _ (cut_step_zero _) (cut_step_two _) (front_sameFace _)

theorem restrict_cut (r : Nat) (hr : 0<r) (i : Fin 4) :
    restrict (baseFace (2*r-1)) (cuts r) (enumeration r hr i)=
      enumeration r hr (CountingFourCuts.cycle i) := by
  have h := congrArg (fun σ : Equiv.Perm (Fin 4)=>enumeration r hr (σ i)) (numbered_cycle r hr)
  change enumeration r hr ((enumeration r hr).symm
    (restrict (baseFace (2*r-1)) (cuts r) (enumeration r hr i)))=
      enumeration r hr (CountingFourCuts.cycle i) at h
  rw [Equiv.apply_symm_apply] at h
  exact h

#print axioms restrict_cut
end CountingLongEdgeCuts
