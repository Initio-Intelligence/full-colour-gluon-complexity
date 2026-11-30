import GluonHardness.CNFVariableRibbonPorts
import GluonHardness.ClauseRibbonCore

/-! An auxiliary global occurrence graph: variable cycles and clause cycles,
joined by the signed literal edges. A two-occurrence clause has two parallel
clique edges; deleting one will recover the existing executable simple clique.
No alternate executable compiler is introduced here. -/
noncomputable section
namespace SourceCountingReduction.CNFOrderedRibbon
open CoalitionRibbonSplice CombinatorialMap.EdgeInsertion ClauseRibbon

abbrev Darts (O : Nat) := Fin O × Fin 8
abbrev Vertices (O : Nat) := Fin O × Fin 3

def rotate {O : Nat} (ν θ : Equiv.Perm (Fin O)) (sign : Fin O → Bool) (d : Darts O) : Darts O :=
  ![(ν.symm d.1,3),(d.1,if sign d.1 then 2 else 4),(d.1,1),
    (ν d.1,if sign (ν d.1) then 4 else 0),(d.1,if sign d.1 then 0 else 2),
    (d.1,6),(θ.symm d.1,7),(θ d.1,5)] d.2

def unrotate {O : Nat} (ν θ : Equiv.Perm (Fin O)) (sign : Fin O → Bool) (d : Darts O) : Darts O :=
  ![(if sign d.1 then (d.1,4) else (ν.symm d.1,3)),(d.1,2),
    (d.1,if sign d.1 then 1 else 4),(ν d.1,0),
    (if sign d.1 then (ν.symm d.1,3) else (d.1,1)),
    (θ.symm d.1,7),(d.1,5),(θ d.1,6)] d.2

def rotation {O : Nat} (ν θ : Equiv.Perm (Fin O)) (sign : Fin O → Bool) : Equiv.Perm (Darts O) where
  toFun := rotate ν θ sign
  invFun := unrotate ν θ sign
  left_inv := by
    rintro ⟨o,i⟩
    fin_cases i <;> simp [rotate,unrotate] <;> split_ifs <;> simp_all [rotate,unrotate]
  right_inv := by
    rintro ⟨o,i⟩
    fin_cases i <;> simp [rotate,unrotate] <;> split_ifs <;> simp_all [rotate,unrotate]

def flip {O : Nat} : Equiv.Perm (Darts O) := Equiv.prodCongr (Equiv.refl _) {
  toFun := ![1,0,3,2,5,4,7,6]
  invFun := ![1,0,3,2,5,4,7,6]
  left_inv := by decide +kernel
  right_inv := by decide +kernel }

def boundary {O : Nat} (ν θ : Equiv.Perm (Fin O)) (sign : Fin O → Bool) : Equiv.Perm (Darts O) :=
  flip.trans (rotation ν θ sign).symm

def vertexLabel {O : Nat} (ν θ : Equiv.Perm (Fin O)) (sign : Fin O → Bool)
    (d : Darts O) : Vertices O :=
  ![(d.1,0),(d.1,1),(d.1,1),(ν d.1,0),(d.1,if sign d.1 then 0 else 1),
    (d.1,2),(d.1,2),(θ d.1,2)] d.2

def vertexRep {O : Nat} (v : Vertices O) : Darts O := (v.1,![0,2,5] v.2)
def vertexDistance {O : Nat} (d : Darts O) : Nat := ![0,1,0,1,2,0,1,2] d.2

theorem vertex_rep {O : Nat} (ν θ : Equiv.Perm (Fin O)) (sign : Fin O → Bool) (v : Vertices O) :
    vertexLabel ν θ sign (vertexRep v)=v := by
  rcases v with ⟨o,i⟩
  fin_cases i <;> rfl

theorem vertex_step {O : Nat} (ν θ : Equiv.Perm (Fin O)) (sign : Fin O → Bool)
    (d : Darts O) : vertexLabel ν θ sign (rotation ν θ sign d)=vertexLabel ν θ sign d := by
  rcases d with ⟨o,i⟩
  fin_cases i <;> simp [rotation,rotate,vertexLabel] <;> split_ifs <;> simp_all [vertexLabel]

theorem vertex_reach {O : Nat} (ν θ : Equiv.Perm (Fin O)) (sign : Fin O → Bool)
    (d : Darts O) :
    (rotation ν θ sign ^ vertexDistance d) (vertexRep (vertexLabel ν θ sign d))=d := by
  rcases d with ⟨o,i⟩
  fin_cases i <;> simp [vertexDistance,vertexRep,vertexLabel,pow_succ,Equiv.Perm.mul_apply,rotation,rotate] <;>
    split_ifs <;> simp_all [rotate]

theorem vertex_count {O : Nat} (ν θ : Equiv.Perm (Fin O)) (sign : Fin O → Bool) :
    orbitCount (rotation ν θ sign)=O*3 := by
  let e : Cycles (rotation ν θ sign) ≃ Vertices O :=
    orbitLabelEquiv _ (vertexLabel ν θ sign) vertexRep (vertex_step ν θ sign)
      (vertex_rep ν θ sign) (fun d => by
        have h : (rotation ν θ sign).SameCycle (vertexRep (vertexLabel ν θ sign d))
            ((rotation ν θ sign ^ vertexDistance d) (vertexRep (vertexLabel ν θ sign d))) :=
          (Equiv.Perm.SameCycle.refl _ _).pow_right
        simpa only [vertex_reach] using h)
  simpa only [orbitCount,Cycles,Vertices,Fintype.card_prod,Fintype.card_fin] using Fintype.card_congr e

def external {O : Nat} (d : Fin O × Fin 2) : Darts O :=
  (d.1,if d.2=0 then 4 else 5)
def insideVariable {O : Nat} (o : Fin O) : Darts O := (o,0)
def insideClause {O : Nat} (o : Fin O) : Darts O := (o,6)

theorem inside_variable_step {O : Nat} (ν θ : Equiv.Perm (Fin O)) (sign : Fin O → Bool)
    (o : Fin O) : (boundary ν θ sign ^ 2) (insideVariable o)=insideVariable (ν o) := by
  simp [boundary,insideVariable,flip,rotation,unrotate,pow_succ,Equiv.Perm.mul_apply]

theorem inside_clause_step {O : Nat} (ν θ : Equiv.Perm (Fin O)) (sign : Fin O → Bool)
    (o : Fin O) : boundary ν θ sign (insideClause o)=insideClause (θ o) := by
  simp [boundary,insideClause,flip,rotation,unrotate]

theorem external_zero_step {O : Nat} (ν θ : Equiv.Perm (Fin O)) (sign : Fin O → Bool)
    (o : Fin O) : (boundary ν θ sign ^ 2) (external (o,0))=external (θ.symm o,1) := by
  simp [boundary,external,flip,rotation,unrotate,pow_succ,Equiv.Perm.mul_apply]

theorem external_one_step {O : Nat} (ν θ : Equiv.Perm (Fin O)) (sign : Fin O → Bool)
    (o : Fin O) :
    (boundary ν θ sign ^ ((if sign (ν.symm o) then 2 else 1)+(if sign o then 1 else 2)))
      (external (o,1))=external (ν.symm o,0) := by
  cases hs : sign o <;> cases hp : sign (ν.symm o) <;>
    simp [boundary,external,flip,rotation,unrotate,pow_succ,Equiv.Perm.mul_apply,hs,hp]

#print axioms vertex_count
#print axioms external_zero_step
#print axioms external_one_step
end SourceCountingReduction.CNFOrderedRibbon
