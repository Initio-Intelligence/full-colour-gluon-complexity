import GluonHardness.ClauseRibbonOrbit

/-! The actual new face quotient is the old face quotient plus one new face
for every source occurrence. No Euler/planarity conclusion is a premise. -/
noncomputable section
namespace SourceCountingReduction.ClauseRibbon
open CombinatorialMap.EdgeInsertion
variable {O : Type*} [Fintype O] [DecidableEq O]

@[simp] theorem faceStates_external (θ : Equiv.Perm O) (d : O × Fin 2) :
    faceStates θ (external d)=.inl d := (faceStates θ).apply_symm_apply (.inl d)
@[simp] theorem faceStates_inner (θ : Equiv.Perm O) (o : O) (j : Fin 4) :
    faceStates θ (inner θ o j)=.inr (o,j) := (faceStates θ).apply_symm_apply (.inr (o,j))

def faceLabel (ν θ : Equiv.Perm O) (d : (O × Fin 3) × Fin 2) : Cycles (face ν θ) ⊕ O :=
  match faceStates θ d with
  | .inl x => .inl (cycleMk (face ν θ) x)
  | .inr p => .inr p.1

@[simp] theorem faceLabel_external (ν θ : Equiv.Perm O) (d : O × Fin 2) :
    faceLabel ν θ (external d)=.inl (cycleMk (face ν θ) d) := by simp [faceLabel]
@[simp] theorem faceLabel_inner (ν θ : Equiv.Perm O) (o : O) (j : Fin 4) :
    faceLabel ν θ (inner θ o j)=.inr o := by simp [faceLabel]

theorem faceLabel_step (ν θ : Equiv.Perm O) (d : (O × Fin 3) × Fin 2) :
    faceLabel ν θ (expandedFace ν θ d)=faceLabel ν θ d := by
  obtain ⟨x,rfl⟩ := (faceStates θ).symm.surjective d
  rcases x with d|⟨o,j⟩
  · change faceLabel ν θ (expandedFace ν θ (external d))=faceLabel ν θ (external d)
    rw [←external_step]
    simp
  · change faceLabel ν θ (expandedFace ν θ (inner θ o j))=faceLabel ν θ (inner θ o j)
    rw [inner_step]
    simp

def faceRep (ν θ : Equiv.Perm O) : Cycles (face ν θ) ⊕ O → (O × Fin 3) × Fin 2
  | .inl q => external q.out
  | .inr o => inner θ o 0

theorem faceRep_label (ν θ : Equiv.Perm O) (x : Cycles (face ν θ) ⊕ O) :
    faceLabel ν θ (faceRep ν θ x)=x := by
  rcases x with q|o
  · simp only [faceRep,faceLabel_external]
    exact congrArg Sum.inl (Quotient.out_eq q)
  · simp [faceRep]

theorem inner_reaches (ν θ : Equiv.Perm O) (o : O) (j : Fin 4) :
    (expandedFace ν θ).SameCycle (inner θ o 0) (inner θ o j) := by
  have hp : ((expandedFace ν θ)^j.val) (inner θ o 0)=inner θ o j := by
    fin_cases j <;> simp [pow_succ,Equiv.Perm.mul_apply,inner_step,nextFour]
  have hh : (expandedFace ν θ).SameCycle (inner θ o 0)
      (((expandedFace ν θ)^j.val) (inner θ o 0)) := (Equiv.Perm.SameCycle.refl _ _).pow_right
  simpa only [hp] using hh

theorem faceRep_reaches (ν θ : Equiv.Perm O) (d : (O × Fin 3) × Fin 2) :
    (expandedFace ν θ).SameCycle (faceRep ν θ (faceLabel ν θ d)) d := by
  obtain ⟨x,rfl⟩ := (faceStates θ).symm.surjective d
  rcases x with d|⟨o,j⟩
  · change (expandedFace ν θ).SameCycle (faceRep ν θ (faceLabel ν θ (external d))) (external d)
    rw [faceLabel_external]
    exact sameCycle_map (face ν θ) (expandedFace ν θ) external (external_step ν θ) (cycle_out _ d)
  · change (expandedFace ν θ).SameCycle (faceRep ν θ (faceLabel ν θ (inner θ o j))) (inner θ o j)
    rw [faceLabel_inner]
    exact inner_reaches ν θ o j

def faceEquiv (ν θ : Equiv.Perm O) : Cycles (expandedFace ν θ) ≃ Cycles (face ν θ) ⊕ O :=
  orbitLabelEquiv _ (faceLabel ν θ) (faceRep ν θ) (faceLabel_step ν θ)
    (faceRep_label ν θ) (faceRep_reaches ν θ)

theorem face_count (ν θ : Equiv.Perm O) :
    orbitCount (expandedFace ν θ)=orbitCount (face ν θ)+Fintype.card O := by
  have h := Fintype.card_congr (faceEquiv ν θ)
  simpa only [Fintype.card_sum,orbitCount,Cycles] using h

#print axioms faceEquiv
#print axioms face_count
end SourceCountingReduction.ClauseRibbon
