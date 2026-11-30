import GluonHardness.CNFVariableRibbonComponents
import Mathlib.Tactic.IntervalCases

/-! The attachment leaves occur around each outside face in precisely the
inverse supplied occurrence order, independently of literal signs. -/
noncomputable section
namespace SourceCountingReduction.CNFVariableRibbon
open CoalitionRibbonSplice CombinatorialMap.EdgeInsertion ClauseRibbon

theorem terminal_depart {O : Nat} (ν : Equiv.Perm (Fin O)) (sign : Fin O → Bool)
    (o : Fin O) :
    (boundary ν sign ^ (if sign o then 1 else 2)) (terminal o)=outside (ν.symm o) := by
  cases hs : sign o <;>
    simp [boundary,terminal,outside,flip,rotation,unrotate,
      pow_succ,Equiv.Perm.mul_apply,hs]

def terminalGap {O : Nat} (ν : Equiv.Perm (Fin O)) (sign : Fin O → Bool) (o : Fin O) : Nat :=
  (if sign (ν.symm o) then 3 else 2)+(if sign o then 1 else 2)

theorem terminal_next {O : Nat} (ν : Equiv.Perm (Fin O)) (sign : Fin O → Bool)
    (o : Fin O) :
    (boundary ν sign ^ terminalGap ν sign o) (terminal o)=terminal (ν.symm o) := by
  rw [terminalGap,pow_add,Equiv.Perm.mul_apply,terminal_depart,terminal_outside]

theorem terminal_gap_pos {O : Nat} (ν : Equiv.Perm (Fin O)) (sign : Fin O → Bool)
    (o : Fin O) : 0<terminalGap ν sign o := by
  unfold terminalGap
  split_ifs <;> omega

theorem terminal_before_next {O : Nat} (ν : Equiv.Perm (Fin O)) (sign : Fin O → Bool)
    (o : Fin O) (k : Nat) (hk : 0<k) (hlt : k<terminalGap ν sign o) :
    ((boundary ν sign ^ k) (terminal o)).2≠5 := by
  cases hs : sign o <;> cases hp : sign (ν.symm o) <;>
    simp only [terminalGap,hs,hp,Bool.false_eq_true,ite_false,ite_true] at hlt <;>
    interval_cases k <;>
    simp [boundary,terminal,flip,rotation,unrotate,pow_succ,Equiv.Perm.mul_apply,hs,hp]

theorem terminal_face_iff {O : Nat} (ν : Equiv.Perm (Fin O)) (sign : Fin O → Bool)
    (o p : Fin O) :
    (boundary ν sign).SameCycle (terminal o) (terminal p) ↔ ν.SameCycle o p := by
  constructor
  · intro h
    have he := congrArg (faceEquiv ν sign) (Quotient.sound h)
    have hc : cycleMk ν o=cycleMk ν p := congrArg Prod.fst he
    exact Quotient.exact hc
  · intro h
    apply @Quotient.exact _ (Equiv.Perm.SameCycle.setoid (boundary ν sign))
      (terminal o) (terminal p)
    apply (faceEquiv ν sign).injective
    change faceLabel ν (terminal o)=faceLabel ν (terminal p)
    simp only [faceLabel,terminal,faceSide]
    exact congrArg (fun q => (q, (1 : Fin 2))) (Quotient.sound h)

#print axioms terminal_next
#print axioms terminal_before_next
#print axioms terminal_face_iff
end SourceCountingReduction.CNFVariableRibbon
