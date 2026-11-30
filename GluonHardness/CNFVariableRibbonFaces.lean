import GluonHardness.CNFVariableRibbon
import GluonHardness.ClauseRibbonOrbit

/-! Exact faces and connectivity of arbitrary signed occurrence-cycle disks.
Each cycle of the supplied successor has one inside face and one outside face.
The signs only move attachment leaves along the outside face. -/
noncomputable section
namespace SourceCountingReduction.CNFVariableRibbon
open CoalitionRibbonSplice CombinatorialMap.EdgeInsertion ClauseRibbon

def faceSide {O : Nat} (d : Darts O) : Fin 2 :=
  if d.2=0 ∨ d.2=2 then 0 else 1

def faceLabel {O : Nat} (ν : Equiv.Perm (Fin O)) (d : Darts O) : Cycles ν × Fin 2 :=
  (cycleMk ν d.1,faceSide d)

def faceRep {O : Nat} (ν : Equiv.Perm (Fin O)) (p : Cycles ν × Fin 2) : Darts O :=
  if p.2=0 then inside p.1.out else outside p.1.out

theorem faceLabel_step {O : Nat} (ν : Equiv.Perm (Fin O)) (sign : Fin O → Bool)
    (d : Darts O) : faceLabel ν (boundary ν sign d)=faceLabel ν d := by
  rcases d with ⟨o,i⟩
  fin_cases i <;> cases hs : sign o <;>
    simp [faceLabel,faceSide,boundary,flip,rotation,unrotate,hs]

theorem faceRep_label {O : Nat} (ν : Equiv.Perm (Fin O)) (p : Cycles ν × Fin 2) :
    faceLabel ν (faceRep ν p)=p := by
  rcases p with ⟨q,s⟩
  fin_cases s
  · simpa [faceLabel,faceSide,faceRep,inside,cycleMk]
      using congrArg (fun x => (x, (0 : Fin 2))) (Quotient.out_eq q)
  · simpa [faceLabel,faceSide,faceRep,outside,cycleMk]
      using congrArg (fun x => (x, (1 : Fin 2))) (Quotient.out_eq q)

def faceAnchor {O : Nat} (d : Darts O) : Darts O :=
  if faceSide d=0 then inside d.1 else outside d.1

def faceDistance {O : Nat} (sign : Fin O → Bool) (d : Darts O) : Nat :=
  ![0,if sign d.1 then 1 else 3,1,0,if sign d.1 then 2 else 1,
    if sign d.1 then 3 else 2] d.2

theorem faceAnchor_reach {O : Nat} (ν : Equiv.Perm (Fin O)) (sign : Fin O → Bool)
    (d : Darts O) : (boundary ν sign ^ faceDistance sign d) (faceAnchor d)=d := by
  rcases d with ⟨o,i⟩
  fin_cases i <;> cases hs : sign o <;>
    simp [faceAnchor,faceSide,faceDistance,inside,outside,boundary,flip,rotation,unrotate,
      pow_succ,Equiv.Perm.mul_apply,hs]

theorem faceRep_reaches {O : Nat} (ν : Equiv.Perm (Fin O)) (sign : Fin O → Bool)
    (d : Darts O) : (boundary ν sign).SameCycle (faceRep ν (faceLabel ν d)) d := by
  have hi : (boundary ν sign).SameCycle (inside (cycleMk ν d.1).out) (inside d.1) :=
    (sameCycle_map ν (boundary ν sign ^ 2) inside
      (fun o => (inside_step ν sign o).symm) (cycle_out ν d.1)).of_pow
  have ho : (boundary ν sign).SameCycle (outside (cycleMk ν d.1).out) (outside d.1) :=
    (sameCycle_map ν.symm (boundary ν sign ^ 4) outside
      (fun o => (outside_step ν sign o).symm)
      (Equiv.Perm.sameCycle_inv.mpr (cycle_out ν d.1))).of_pow
  have ha : (boundary ν sign).SameCycle (faceRep ν (faceLabel ν d)) (faceAnchor d) := by
    by_cases h : faceSide d=0
    · simpa [faceRep,faceLabel,faceAnchor,h] using hi
    · simpa [faceRep,faceLabel,faceAnchor,h] using ho
  have hb : (boundary ν sign).SameCycle (faceAnchor d)
      ((boundary ν sign ^ faceDistance sign d) (faceAnchor d)) :=
    (Equiv.Perm.SameCycle.refl _ _).pow_right
  rw [faceAnchor_reach] at hb
  exact ha.trans hb

def faceEquiv {O : Nat} (ν : Equiv.Perm (Fin O)) (sign : Fin O → Bool) :
    Cycles (boundary ν sign) ≃ Cycles ν × Fin 2 :=
  orbitLabelEquiv _ (faceLabel ν) (faceRep ν) (faceLabel_step ν sign)
    (faceRep_label ν) (faceRep_reaches ν sign)

theorem face_count {O : Nat} (ν : Equiv.Perm (Fin O)) (sign : Fin O → Bool) :
    orbitCount (boundary ν sign)=orbitCount ν*2 := by
  have h := Fintype.card_congr (faceEquiv ν sign)
  simpa only [Fintype.card_prod,Fintype.card_fin,orbitCount,Cycles] using h

#print axioms faceEquiv
#print axioms face_count
end SourceCountingReduction.CNFVariableRibbon
