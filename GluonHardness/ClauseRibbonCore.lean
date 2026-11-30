import GluonHardness.PermutationCycles

/-! Global incidence-ribbon clause substitution. Both source variable and clause
permutations are parameters, so different clause orientations are permitted. -/
noncomputable section
namespace SourceCountingReduction.ClauseRibbon
open CombinatorialMap.EdgeInsertion
variable {O : Type*}

def incidenceRotation (ν θ : Equiv.Perm O) : Equiv.Perm (O × Fin 2) where
  toFun d := (if d.2=0 then ν d.1 else θ d.1,d.2)
  invFun d := (if d.2=0 then ν.symm d.1 else θ.symm d.1,d.2)
  left_inv := by rintro ⟨o,s⟩; fin_cases s <;> simp
  right_inv := by rintro ⟨o,s⟩; fin_cases s <;> simp

def flip : Equiv.Perm (O × Fin 2) := Equiv.prodCongr (Equiv.refl O) (Equiv.swap 0 1)
def face (ν θ : Equiv.Perm O) : Equiv.Perm (O × Fin 2) :=
  flip.trans (incidenceRotation ν θ).symm

def variableFan (ν : Equiv.Perm O) : Equiv.Perm (O × Fin 3) where
  toFun d := ![(d.1,1),(ν d.1,2),(d.1,0)] d.2
  invFun d := ![(d.1,2),(d.1,0),(ν.symm d.1,1)] d.2
  left_inv := by rintro ⟨o,j⟩; fin_cases j <;> simp
  right_inv := by rintro ⟨o,j⟩; fin_cases j <;> simp

def clauseFan (θ : Equiv.Perm O) : Equiv.Perm (O × Fin 3) where
  toFun d := ![(θ d.1,0),(θ.symm d.1,2),(θ d.1,1)] d.2
  invFun d := ![(θ.symm d.1,0),(θ.symm d.1,2),(θ d.1,1)] d.2
  left_inv := by rintro ⟨o,j⟩; fin_cases j <;> simp
  right_inv := by rintro ⟨o,j⟩; fin_cases j <;> simp

def expandedRotation (ν θ : Equiv.Perm O) := incidenceRotation (variableFan ν) (clauseFan θ)
def expandedFace (ν θ : Equiv.Perm O) := face (variableFan ν) (clauseFan θ)

@[simp] theorem face_zero (ν θ : Equiv.Perm O) (o : O) : face ν θ (o,0)=(θ.symm o,1) := by
  simp [face,flip,incidenceRotation]
@[simp] theorem face_one (ν θ : Equiv.Perm O) (o : O) : face ν θ (o,1)=(ν.symm o,0) := by
  simp [face,flip,incidenceRotation]

def external (d : O × Fin 2) : (O × Fin 3) × Fin 2 :=
  if d.2=0 then ((d.1,1),0) else ((d.1,2),1)

theorem external_step (ν θ : Equiv.Perm O) (d : O × Fin 2) :
    external (face ν θ d)=expandedFace ν θ (external d) := by
  rcases d with ⟨o,s⟩
  fin_cases s <;> simp [external,expandedFace,variableFan,clauseFan]

/-- Each old occurrence creates one actual bounded four-cycle. -/
def inner (θ : Equiv.Perm O) (o : O) (j : Fin 4) : (O × Fin 3) × Fin 2 :=
  ![((o,0),0),((θ.symm o,0),1),((θ.symm o,2),0),((o,1),1)] j

def nextFour (j : Fin 4) : Fin 4 := ⟨(j.val+1)%4,Nat.mod_lt _ (by decide)⟩

theorem inner_step (ν θ : Equiv.Perm O) (o : O) (j : Fin 4) :
    expandedFace ν θ (inner θ o j)=inner θ o (nextFour j) := by
  fin_cases j <;> simp [expandedFace,inner,nextFour,variableFan,clauseFan]

/-- Literal dart decomposition: old external boundary states plus four new states
per source occurrence. The face intertwining is proved, not assumed. -/
def faceStates (θ : Equiv.Perm O) : ((O × Fin 3) × Fin 2) ≃ ((O × Fin 2) ⊕ (O × Fin 4)) where
  toFun d := if d.2=0 then
    ![Sum.inr (d.1.1,0),Sum.inl (d.1.1,0),Sum.inr (θ d.1.1,2)] d.1.2 else
    ![Sum.inr (θ d.1.1,1),Sum.inr (d.1.1,3),Sum.inl (d.1.1,1)] d.1.2
  invFun := Sum.elim external (fun p=>inner θ p.1 p.2)
  left_inv := by
    rintro ⟨⟨o,j⟩,s⟩
    fin_cases s <;> fin_cases j <;> simp [external,inner]
  right_inv := by
    rintro (⟨o,s⟩|⟨o,j⟩)
    · fin_cases s <;> simp [external]
    · fin_cases j <;> simp [inner]

#print axioms external_step
#print axioms inner_step
#print axioms faceStates
end SourceCountingReduction.ClauseRibbon
