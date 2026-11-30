import GluonHardness.ClauseRibbonVertices
import GluonHardness.PermutationPairTransport

/-! Actual rotation/edge connectivity quotients are preserved by substitution. -/
noncomputable section
namespace SourceCountingReduction.ClauseRibbon
open CoalitionRibbonSplice
variable {O : Type*}

theorem pair_inverse (ν θ : Equiv.Perm O) (o : O) : pairMk ν θ (θ.symm o)=pairMk ν θ o := by
  simpa using pair_edge ν θ (θ.symm o)

theorem incidence_side (ν θ : Equiv.Perm O) (o : O) (s : Fin 2) :
    pairMk (incidenceRotation ν θ) flip (o,s)=pairMk (incidenceRotation ν θ) flip (o,0) := by
  fin_cases s
  · rfl
  · simpa [flip] using (pair_edge (incidenceRotation ν θ) flip (o,0)).symm

def incidenceComponentEquiv (ν θ : Equiv.Perm O) :
    PairComponents (incidenceRotation ν θ) flip ≃ PairComponents ν θ where
  toFun := Quot.lift (fun d=>pairMk ν θ d.1) (by
    rintro ⟨o,s⟩ y (rfl|rfl)
    · fin_cases s
      · exact pair_rotation ν θ o
      · exact pair_edge ν θ o
    · rfl)
  invFun := Quot.lift (fun o=>pairMk (incidenceRotation ν θ) flip (o,0)) (by
    intro o p h
    rcases h with rfl|rfl
    · simpa [incidenceRotation] using pair_rotation (incidenceRotation ν θ) flip (o,0)
    · calc
        _ = pairMk (incidenceRotation ν θ) flip (o,1) := (incidence_side ν θ o 1).symm
        _ = pairMk (incidenceRotation ν θ) flip (θ o,1) := by
          simpa [incidenceRotation] using pair_rotation (incidenceRotation ν θ) flip (o,1)
        _ = _ := incidence_side ν θ (θ o) 1)
  left_inv q := by
    induction q using Quot.ind with
    | mk d => exact (incidence_side ν θ d.1 d.2).symm
  right_inv q := by induction q using Quot.ind with | mk o => rfl

def expandedComponentMk (ν θ : Equiv.Perm O) (d : O × Fin 3) :=
  pairMk (variableFan ν) (clauseFan θ) d

theorem expanded_strand (ν θ : Equiv.Perm O) (o : O) (j : Fin 3) :
    expandedComponentMk ν θ (o,j)=expandedComponentMk ν θ (o,0) := by
  fin_cases j
  · rfl
  · simpa [expandedComponentMk,variableFan] using
      (pair_rotation (variableFan ν) (clauseFan θ) (o,0)).symm
  · simpa [expandedComponentMk,variableFan] using
      pair_rotation (variableFan ν) (clauseFan θ) (o,2)

theorem expanded_variable (ν θ : Equiv.Perm O) (o : O) :
    expandedComponentMk ν θ (o,0)=expandedComponentMk ν θ (ν o,0) := by
  have h := pair_rotation (variableFan ν) (clauseFan θ) (o,1)
  change expandedComponentMk ν θ (o,1)=expandedComponentMk ν θ (ν o,2) at h
  exact (expanded_strand ν θ o 1).symm.trans
    (h.trans (expanded_strand ν θ (ν o) 2))

theorem expanded_clause (ν θ : Equiv.Perm O) (o : O) :
    expandedComponentMk ν θ (o,0)=expandedComponentMk ν θ (θ o,0) := by
  simpa [expandedComponentMk,clauseFan] using pair_edge (variableFan ν) (clauseFan θ) (o,0)

def fanComponentEquiv (ν θ : Equiv.Perm O) :
    PairComponents (variableFan ν) (clauseFan θ) ≃ PairComponents ν θ where
  toFun := Quot.lift (fun d=>pairMk ν θ d.1) (by
    rintro ⟨o,j⟩ y (rfl|rfl)
    · fin_cases j
      · rfl
      · exact pair_rotation ν θ o
      · rfl
    · fin_cases j
      · exact pair_edge ν θ o
      · exact (pair_inverse ν θ o).symm
      · exact pair_edge ν θ o)
  invFun := Quot.lift (fun o=>expandedComponentMk ν θ (o,0)) (by
    intro o p h
    rcases h with rfl|rfl
    · exact expanded_variable ν θ o
    · exact expanded_clause ν θ o)
  left_inv q := by
    induction q using Quot.ind with
    | mk d => exact (expanded_strand ν θ d.1 d.2).symm
  right_inv q := by induction q using Quot.ind with | mk o => rfl

def componentEquiv (ν θ : Equiv.Perm O) :
    PairComponents (expandedRotation ν θ) flip ≃ PairComponents (incidenceRotation ν θ) flip :=
  ((incidenceComponentEquiv (variableFan ν) (clauseFan θ)).trans (fanComponentEquiv ν θ)).trans
    (incidenceComponentEquiv ν θ).symm

theorem component_count [Finite O] (ν θ : Equiv.Perm O) :
    Fintype.card (PairComponents (expandedRotation ν θ) flip)=
      Fintype.card (PairComponents (incidenceRotation ν θ) flip) := Fintype.card_congr (componentEquiv ν θ)

#print axioms incidenceComponentEquiv
#print axioms fanComponentEquiv
#print axioms component_count
end SourceCountingReduction.ClauseRibbon
