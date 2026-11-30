import GluonHardness.CNFOrderedRibbonComponents
import GluonHardness.ClauseRibbonComponents

/-! Exact Euler-defect preservation from the actual source incidence ribbon to
the auxiliary occurrence-cycle graph. -/
noncomputable section
namespace SourceCountingReduction.CNFOrderedRibbon
open CoalitionRibbonSplice CombinatorialMap.EdgeInsertion

theorem incidence_components {O : Nat} (ν θ : Equiv.Perm (Fin O)) :
    Fintype.card (PairComponents (ClauseRibbon.incidenceRotation ν θ) ClauseRibbon.flip)=
      Fintype.card (PairComponents ν θ) :=
  Fintype.card_congr (ClauseRibbon.incidenceComponentEquiv ν θ)

theorem euler_defect_preserved {O : Nat} (ν θ : Equiv.Perm (Fin O)) (sign : Fin O → Bool) :
    (orbitCount (rotation ν θ sign) : Int)-(4*O : Int)+orbitCount (boundary ν θ sign)-
        2*Fintype.card (PairComponents (rotation ν θ sign) flip)=
      (orbitCount (ClauseRibbon.incidenceRotation ν θ) : Int)-O+orbitCount (ClauseRibbon.face ν θ)-
        2*Fintype.card (PairComponents (ClauseRibbon.incidenceRotation ν θ) ClauseRibbon.flip) := by
  rw [vertex_count,face_count,component_count,ClauseRibbon.incidence_count,incidence_components]
  push_cast
  ring

theorem genus_zero_of_incidence {O : Nat} (ν θ : Equiv.Perm (Fin O)) (sign : Fin O → Bool)
    (hsource : (orbitCount (ClauseRibbon.incidenceRotation ν θ) : Int)-O+
      orbitCount (ClauseRibbon.face ν θ)=
        2*Fintype.card (PairComponents (ClauseRibbon.incidenceRotation ν θ) ClauseRibbon.flip)) :
    (orbitCount (rotation ν θ sign) : Int)-(4*O : Int)+orbitCount (boundary ν θ sign)=
      2*Fintype.card (PairComponents (rotation ν θ sign) flip) := by
  have h := euler_defect_preserved ν θ sign
  omega

#print axioms euler_defect_preserved
#print axioms genus_zero_of_incidence
end SourceCountingReduction.CNFOrderedRibbon
