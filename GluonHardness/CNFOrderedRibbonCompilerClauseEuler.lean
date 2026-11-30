import GluonHardness.CNFOrderedRibbonCompilerClauseOrders

/-! Transfer the proved substitution Euler identity through the exact compiler
occurrence enumeration. All conjugacies use actual permutations. -/
noncomputable section
namespace SourceCountingReduction.ClauseRibbon
open Cslib.Logic.PL CNFIndependentFormula CoalitionRibbonSplice CombinatorialMap.EdgeInsertion

variable {n : Nat} (l : Fin n → Fin 3 → Literal Nat) (reversed : Fin n → Bool)
  (ν : Equiv.Perm (Fin n × Fin 3))

def compiledDartEquiv : (((Fin n × Fin 3) × Fin 3) × Fin 2) ≃
    (Fin (occs (ExactOneToOrdinarySAT.compile (sourceClauses l))).length × Fin 2) :=
  Equiv.prodCongr (compiledOccurrenceEquiv l reversed) (Equiv.refl _)

theorem compiledDart_rotation (d : ((Fin n × Fin 3) × Fin 3) × Fin 2) :
    compiledDartEquiv l reversed (expandedRotation ν (globalClauseOrder reversed) d)=
      incidenceRotation (compiledVariableOrder l reversed ν) (compiledClauseOrder l reversed)
        (compiledDartEquiv l reversed d) := by
  rcases d with ⟨d,s⟩
  fin_cases s <;>
    simp [expandedRotation,incidenceRotation,compiledDartEquiv,
      compiledVariableOrder_step,compiledClauseOrder_step]

theorem compiledDart_flip (d : ((Fin n × Fin 3) × Fin 3) × Fin 2) :
    compiledDartEquiv l reversed (flip d)=flip (compiledDartEquiv l reversed d) := rfl

theorem compiledDart_face (d : ((Fin n × Fin 3) × Fin 3) × Fin 2) :
    compiledDartEquiv l reversed (expandedFace ν (globalClauseOrder reversed) d)=
      face (compiledVariableOrder l reversed ν) (compiledClauseOrder l reversed)
        (compiledDartEquiv l reversed d) := by
  have hinv (x : ((Fin n × Fin 3) × Fin 3) × Fin 2) :
      compiledDartEquiv l reversed ((expandedRotation ν (globalClauseOrder reversed)).symm x)=
        (incidenceRotation (compiledVariableOrder l reversed ν) (compiledClauseOrder l reversed)).symm
          (compiledDartEquiv l reversed x) := by
    apply (incidenceRotation (compiledVariableOrder l reversed ν) (compiledClauseOrder l reversed)).injective
    rw [←compiledDart_rotation,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  change compiledDartEquiv l reversed ((expandedRotation ν (globalClauseOrder reversed)).symm (flip d))=_
  rw [hinv,compiledDart_flip]
  rfl

theorem compiled_incidence_euler
    (hsource : (orbitCount (incidenceRotation ν (globalClauseOrder reversed)) : Int)-
      Fintype.card (Fin n × Fin 3)+orbitCount (face ν (globalClauseOrder reversed))=
        2*Fintype.card (PairComponents (incidenceRotation ν (globalClauseOrder reversed)) flip)) :
    (orbitCount (incidenceRotation (compiledVariableOrder l reversed ν) (compiledClauseOrder l reversed)) : Int)-
      (occs (ExactOneToOrdinarySAT.compile (sourceClauses l))).length+
      orbitCount (face (compiledVariableOrder l reversed ν) (compiledClauseOrder l reversed))=
      2*Fintype.card (PairComponents
        (incidenceRotation (compiledVariableOrder l reversed ν) (compiledClauseOrder l reversed)) flip) := by
  have h := genus_zero ν (globalClauseOrder reversed) hsource
  have hv := Fintype.card_congr (cycleTransport (compiledDartEquiv l reversed)
    (expandedRotation ν (globalClauseOrder reversed))
    (incidenceRotation (compiledVariableOrder l reversed ν) (compiledClauseOrder l reversed))
    (compiledDart_rotation l reversed ν))
  have hf := Fintype.card_congr (cycleTransport (compiledDartEquiv l reversed)
    (expandedFace ν (globalClauseOrder reversed))
    (face (compiledVariableOrder l reversed ν) (compiledClauseOrder l reversed))
    (compiledDart_face l reversed ν))
  have hp := Fintype.card_congr (pairTransport (compiledDartEquiv l reversed)
    (expandedRotation ν (globalClauseOrder reversed)) flip
    (incidenceRotation (compiledVariableOrder l reversed ν) (compiledClauseOrder l reversed)) flip
    (compiledDart_rotation l reversed ν) (compiledDart_flip l reversed))
  have he := Fintype.card_congr (compiledOccurrenceEquiv l reversed)
  simp only [Fintype.card_fin] at he
  change orbitCount (expandedRotation ν (globalClauseOrder reversed))=_ at hv
  change orbitCount (expandedFace ν (globalClauseOrder reversed))=_ at hf
  rw [hv,hf,hp,he] at h
  exact h

#print axioms compiled_incidence_euler
end SourceCountingReduction.ClauseRibbon
