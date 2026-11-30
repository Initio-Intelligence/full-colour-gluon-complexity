import GluonHardness.ClauseRibbonOrbit
import GluonHardness.PermutationPairTransport

/-! Variable occurrence-cycle disk with one attachment leaf per occurrence.
The successor is arbitrary and supplied by the incidence embedding; signs
only choose the false/true endpoint of the attachment edge. -/
noncomputable section
namespace SourceCountingReduction.CNFVariableRibbon
open CoalitionRibbonSplice CombinatorialMap.EdgeInsertion ClauseRibbon
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

abbrev Darts (O : Nat) := Fin O × Fin 6
abbrev Vertices (O : Nat) := Fin O × Fin 3

def rotate {O : Nat} (ν : Equiv.Perm (Fin O)) (sign : Fin O → Bool) (d : Darts O) : Darts O :=
  ![(ν.symm d.1,3),(d.1,if sign d.1 then 2 else 4),(d.1,1),
    (ν d.1,if sign (ν d.1) then 4 else 0),(d.1,if sign d.1 then 0 else 2),(d.1,5)] d.2

def unrotate {O : Nat} (ν : Equiv.Perm (Fin O)) (sign : Fin O → Bool) (d : Darts O) : Darts O :=
  ![(if sign d.1 then (d.1,4) else (ν.symm d.1,3)),(d.1,2),
    (d.1,if sign d.1 then 1 else 4),(ν d.1,0),
    (if sign d.1 then (ν.symm d.1,3) else (d.1,1)),(d.1,5)] d.2

def rotation {O : Nat} (ν : Equiv.Perm (Fin O)) (sign : Fin O → Bool) : Equiv.Perm (Darts O) where
  toFun := rotate ν sign
  invFun := unrotate ν sign
  left_inv := by
    rintro ⟨o,i⟩
    fin_cases i <;> simp [rotate,unrotate] <;> split_ifs <;> simp_all [rotate,unrotate]
  right_inv := by
    rintro ⟨o,i⟩
    fin_cases i <;> simp [rotate,unrotate] <;> split_ifs <;> simp_all [rotate,unrotate]

def flip {O : Nat} : Equiv.Perm (Darts O) := Equiv.prodCongr (Equiv.refl _) {
  toFun := ![1,0,3,2,5,4]
  invFun := ![1,0,3,2,5,4]
  left_inv := by decide +kernel
  right_inv := by decide +kernel }

def boundary {O : Nat} (ν : Equiv.Perm (Fin O)) (sign : Fin O → Bool) : Equiv.Perm (Darts O) :=
  flip.trans (rotation ν sign).symm

def vertexLabel {O : Nat} (ν : Equiv.Perm (Fin O)) (sign : Fin O → Bool) (d : Darts O) : Vertices O :=
  ![(d.1,0),(d.1,1),(d.1,1),(ν d.1,0),(d.1,if sign d.1 then 0 else 1),(d.1,2)] d.2

def vertexRep {O : Nat} (v : Vertices O) : Darts O := (v.1,![0,2,5] v.2)
def vertexDistance {O : Nat} (d : Darts O) : Nat := ![0,1,0,1,2,0] d.2

theorem vertex_rep {O : Nat} (ν : Equiv.Perm (Fin O)) (sign : Fin O → Bool) (v : Vertices O) :
    vertexLabel ν sign (vertexRep v)=v := by
  rcases v with ⟨o,i⟩
  fin_cases i <;> rfl

theorem vertex_step {O : Nat} (ν : Equiv.Perm (Fin O)) (sign : Fin O → Bool) (d : Darts O) :
    vertexLabel ν sign (rotation ν sign d)=vertexLabel ν sign d := by
  rcases d with ⟨o,i⟩
  fin_cases i <;> simp [rotation,rotate,vertexLabel] <;> split_ifs <;> simp_all [vertexLabel]

theorem vertex_reach {O : Nat} (ν : Equiv.Perm (Fin O)) (sign : Fin O → Bool) (d : Darts O) :
    (rotation ν sign ^ vertexDistance d) (vertexRep (vertexLabel ν sign d))=d := by
  rcases d with ⟨o,i⟩
  fin_cases i <;> simp [vertexDistance,vertexRep,vertexLabel,pow_succ,Equiv.Perm.mul_apply,rotation,rotate] <;>
    split_ifs <;> simp_all [rotate]

theorem vertex_cycles {O : Nat} (ν : Equiv.Perm (Fin O)) (sign : Fin O → Bool) :
    orbitCount (rotation ν sign)=O*3 := by
  let e : Cycles (rotation ν sign) ≃ Vertices O :=
    orbitLabelEquiv _ (vertexLabel ν sign) vertexRep (vertex_step ν sign)
      (vertex_rep ν sign) (fun d => by
        have h : (rotation ν sign).SameCycle (vertexRep (vertexLabel ν sign d))
            ((rotation ν sign ^ vertexDistance d) (vertexRep (vertexLabel ν sign d))) :=
          (Equiv.Perm.SameCycle.refl _ _).pow_right
        simpa only [vertex_reach] using h)
  simpa only [orbitCount,Cycles,Vertices,Fintype.card_prod,Fintype.card_fin] using Fintype.card_congr e

def inside {O : Nat} (o : Fin O) : Darts O := (o,0)
def outside {O : Nat} (o : Fin O) : Darts O := (o,3)
def terminal {O : Nat} (o : Fin O) : Darts O := (o,5)

theorem inside_step {O : Nat} (ν : Equiv.Perm (Fin O)) (sign : Fin O → Bool) (o : Fin O) :
    (boundary ν sign ^ 2) (inside o)=inside (ν o) := by
  simp [boundary,inside,flip,rotation,unrotate,pow_succ,Equiv.Perm.mul_apply]

theorem outside_step {O : Nat} (ν : Equiv.Perm (Fin O)) (sign : Fin O → Bool) (o : Fin O) :
    (boundary ν sign ^ 4) (outside o)=outside (ν.symm o) := by
  cases hs : sign o <;>
    simp [boundary,outside,flip,rotation,unrotate,pow_succ,Equiv.Perm.mul_apply,hs]

theorem terminal_outside {O : Nat} (ν : Equiv.Perm (Fin O)) (sign : Fin O → Bool) (o : Fin O) :
    (boundary ν sign ^ (if sign o then 3 else 2)) (outside o)=terminal o := by
  cases hs : sign o <;>
    simp [boundary,outside,terminal,flip,rotation,unrotate,pow_succ,Equiv.Perm.mul_apply,hs]

#print axioms vertex_rep
#print axioms vertex_step
#print axioms vertex_reach
#print axioms vertex_cycles
#print axioms inside_step
#print axioms outside_step
#print axioms terminal_outside
end SourceCountingReduction.CNFVariableRibbon
