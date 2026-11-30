import GluonHardness.ClauseRibbonComponents
import GluonHardness.ClauseRibbonFaces

/-! Clause substitution preserves the Euler defect of the actual incidence
permutations. All vertex, face and connected-component counts are proved from
the explicit rotations; no output-planarity certificate is assumed. -/
noncomputable section
namespace SourceCountingReduction.ClauseRibbon
open CombinatorialMap.EdgeInsertion CoalitionRibbonSplice
variable {O : Type*} [Fintype O] [DecidableEq O]

/-- The edge set is tripled, while both the vertex and face counts gain one
per old occurrence and the connected-component count is unchanged. -/
theorem euler_defect_preserved (ν θ : Equiv.Perm O) :
    (orbitCount (expandedRotation ν θ) : Int) - Fintype.card (O × Fin 3) +
        orbitCount (expandedFace ν θ) -
        2 * Fintype.card (PairComponents (expandedRotation ν θ) flip) =
      (orbitCount (incidenceRotation ν θ) : Int) - Fintype.card O +
        orbitCount (face ν θ) -
        2 * Fintype.card (PairComponents (incidenceRotation ν θ) flip) := by
  rw [vertex_count, face_count, component_count, Fintype.card_prod]
  simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  ring

/-- In particular, substitution preserves genus zero in both directions. -/
theorem genus_zero_iff (ν θ : Equiv.Perm O) :
    ((orbitCount (expandedRotation ν θ) : Int) - Fintype.card (O × Fin 3) +
        orbitCount (expandedFace ν θ) =
      2 * Fintype.card (PairComponents (expandedRotation ν θ) flip)) ↔
    ((orbitCount (incidenceRotation ν θ) : Int) - Fintype.card O +
        orbitCount (face ν θ) =
      2 * Fintype.card (PairComponents (incidenceRotation ν θ) flip)) := by
  have h := euler_defect_preserved ν θ
  omega

theorem genus_zero (ν θ : Equiv.Perm O)
    (h : (orbitCount (incidenceRotation ν θ) : Int) - Fintype.card O +
      orbitCount (face ν θ) =
        2 * Fintype.card (PairComponents (incidenceRotation ν θ) flip)) :
    (orbitCount (expandedRotation ν θ) : Int) - Fintype.card (O × Fin 3) +
      orbitCount (expandedFace ν θ) =
        2 * Fintype.card (PairComponents (expandedRotation ν θ) flip) :=
  (genus_zero_iff ν θ).mpr h

#print axioms euler_defect_preserved
#print axioms genus_zero_iff
#print axioms genus_zero
end SourceCountingReduction.ClauseRibbon
