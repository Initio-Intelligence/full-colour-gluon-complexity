import GluonHardness.CNFOrderedRibbonCore

/-! The auxiliary global graph has exactly the old incidence faces plus one
interior face per variable cycle and one per clause cycle. -/
noncomputable section
namespace SourceCountingReduction.CNFOrderedRibbon
open CombinatorialMap.EdgeInsertion ClauseRibbon

abbrev FaceLabel {O : Nat} (ν θ : Equiv.Perm (Fin O)) :=
  Cycles (face ν θ) ⊕ (Cycles ν ⊕ Cycles θ)

def faceLabel {O : Nat} (ν θ : Equiv.Perm (Fin O)) (sign : Fin O → Bool)
    (d : Darts O) : FaceLabel ν θ :=
  ![.inr (.inl (cycleMk ν d.1)),.inl (cycleMk (face ν θ) (d.1,if sign d.1 then 0 else 1)),
    .inr (.inl (cycleMk ν d.1)),.inl (cycleMk (face ν θ) (d.1,0)),
    .inl (cycleMk (face ν θ) (d.1,0)),.inl (cycleMk (face ν θ) (d.1,1)),
    .inr (.inr (cycleMk θ d.1)),.inl (cycleMk (face ν θ) (d.1,1))] d.2

@[simp] theorem faceLabel_external {O : Nat} (ν θ : Equiv.Perm (Fin O)) (sign : Fin O → Bool)
    (d : Fin O × Fin 2) : faceLabel ν θ sign (external d)=.inl (cycleMk (face ν θ) d) := by
  rcases d with ⟨o,s⟩
  fin_cases s <;> rfl

theorem faceLabel_step {O : Nat} (ν θ : Equiv.Perm (Fin O)) (sign : Fin O → Bool)
    (d : Darts O) : faceLabel ν θ sign (boundary ν θ sign d)=faceLabel ν θ sign d := by
  rcases d with ⟨o,i⟩
  have h0 : cycleMk (face ν θ) (θ.symm o,1)=cycleMk (face ν θ) (o,0) := by
    simpa only [face_zero] using cycleMk_step (face ν θ) (o,0)
  have h1 : cycleMk (face ν θ) (ν.symm o,0)=cycleMk (face ν θ) (o,1) := by
    simpa only [face_one] using cycleMk_step (face ν θ) (o,1)
  fin_cases i <;> cases hs : sign o <;>
    simp [faceLabel,boundary,flip,rotation,unrotate,hs,h0,h1]

def faceRep {O : Nat} (ν θ : Equiv.Perm (Fin O)) : FaceLabel ν θ → Darts O
  | .inl q => external q.out
  | .inr (.inl q) => insideVariable q.out
  | .inr (.inr q) => insideClause q.out

theorem faceRep_label {O : Nat} (ν θ : Equiv.Perm (Fin O)) (sign : Fin O → Bool)
    (p : FaceLabel ν θ) : faceLabel ν θ sign (faceRep ν θ p)=p := by
  rcases p with q|(q|q)
  · simpa only [faceRep,faceLabel_external,cycleMk] using congrArg Sum.inl (Quotient.out_eq q)
  · change Sum.inr (Sum.inl (cycleMk ν q.out))=Sum.inr (Sum.inl q)
    exact congrArg (fun x => Sum.inr (Sum.inl x)) (Quotient.out_eq q)
  · change Sum.inr (Sum.inr (cycleMk θ q.out))=Sum.inr (Sum.inr q)
    exact congrArg (fun x => Sum.inr (Sum.inr x)) (Quotient.out_eq q)

theorem external_step_sameCycle {O : Nat} (ν θ : Equiv.Perm (Fin O)) (sign : Fin O → Bool)
    (d : Fin O × Fin 2) :
    (boundary ν θ sign).SameCycle (external d) (external (face ν θ d)) := by
  rcases d with ⟨o,s⟩
  fin_cases s
  · change (boundary ν θ sign).SameCycle (external (o,0)) (external (θ.symm o,1))
    rw [←external_zero_step ν θ sign]
    exact (Equiv.Perm.SameCycle.refl _ _).pow_right
  · change (boundary ν θ sign).SameCycle (external (o,1)) (external (ν.symm o,0))
    rw [←external_one_step ν θ sign]
    exact (Equiv.Perm.SameCycle.refl _ _).pow_right

theorem external_sameCycle {O : Nat} (ν θ : Equiv.Perm (Fin O)) (sign : Fin O → Bool)
    {a b : Fin O × Fin 2} (h : (face ν θ).SameCycle a b) :
    (boundary ν θ sign).SameCycle (external a) (external b) := by
  obtain ⟨k,rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction k with
  | zero => exact Equiv.Perm.SameCycle.refl _ _
  | succ k ih =>
    rw [pow_succ',Equiv.Perm.mul_apply]
    exact ih.trans (external_step_sameCycle ν θ sign _)

theorem outside_reach {O : Nat} (ν θ : Equiv.Perm (Fin O)) (sign : Fin O → Bool)
    (o : Fin O) :
    (boundary ν θ sign ^ (if sign o then 2 else 1)) (o,3)=external (o,0) := by
  cases hs : sign o <;>
    simp [boundary,external,flip,rotation,unrotate,pow_succ,Equiv.Perm.mul_apply,hs]

theorem faceRep_reaches {O : Nat} (ν θ : Equiv.Perm (Fin O)) (sign : Fin O → Bool)
    (d : Darts O) : (boundary ν θ sign).SameCycle (faceRep ν θ (faceLabel ν θ sign d)) d := by
  rcases d with ⟨o,i⟩
  have hv : (boundary ν θ sign).SameCycle (insideVariable (cycleMk ν o).out) (insideVariable o) :=
    (sameCycle_map ν (boundary ν θ sign ^ 2) insideVariable
      (fun o => (inside_variable_step ν θ sign o).symm) (cycle_out ν o)).of_pow
  have hc : (boundary ν θ sign).SameCycle (insideClause (cycleMk θ o).out) (insideClause o) :=
    sameCycle_map θ (boundary ν θ sign) insideClause
      (fun o => (inside_clause_step ν θ sign o).symm) (cycle_out θ o)
  have he (s : Fin 2) : (boundary ν θ sign).SameCycle
      (external (cycleMk (face ν θ) (o,s)).out) (external (o,s)) :=
    external_sameCycle ν θ sign (cycle_out (face ν θ) (o,s))
  fin_cases i
  · exact hv
  · cases hs : sign o
    · have hx : (boundary ν θ sign).SameCycle (external (o,1)) (o,1) := by
        simpa [external,boundary,flip,rotation,unrotate,hs] using
          (Equiv.Perm.SameCycle.refl (boundary ν θ sign) (o,5)).apply_right
      simpa [faceRep,faceLabel,hs] using (he 1).trans hx
    · have hx : (boundary ν θ sign).SameCycle (o,1) (external (o,0)) := by
        simpa [external,boundary,flip,rotation,unrotate,hs] using
          (Equiv.Perm.SameCycle.refl (boundary ν θ sign) (o,1)).apply_right
      simpa [faceRep,faceLabel,hs] using (he 0).trans hx.symm
  · have hx : (boundary ν θ sign).SameCycle (insideVariable o) (o,2) := by
      simpa [insideVariable,boundary,flip,rotation,unrotate] using
        (Equiv.Perm.SameCycle.refl (boundary ν θ sign) (o,0)).apply_right
    exact hv.trans hx
  · have hx : (boundary ν θ sign).SameCycle (o,3) (external (o,0)) := by
      rw [←outside_reach ν θ sign o]
      exact (Equiv.Perm.SameCycle.refl _ _).pow_right
    exact (he 0).trans hx.symm
  · exact he 0
  · exact he 1
  · exact hc
  · have hx : (boundary ν θ sign).SameCycle (o,7) (external (o,1)) := by
      simpa [external,boundary,flip,rotation,unrotate] using
        (Equiv.Perm.SameCycle.refl (boundary ν θ sign) (o,7)).apply_right
    exact (he 1).trans hx.symm

def faceEquiv {O : Nat} (ν θ : Equiv.Perm (Fin O)) (sign : Fin O → Bool) :
    Cycles (boundary ν θ sign) ≃ FaceLabel ν θ :=
  orbitLabelEquiv _ (faceLabel ν θ sign) (faceRep ν θ) (faceLabel_step ν θ sign)
    (faceRep_label ν θ sign) (faceRep_reaches ν θ sign)

theorem face_count {O : Nat} (ν θ : Equiv.Perm (Fin O)) (sign : Fin O → Bool) :
    orbitCount (boundary ν θ sign)=orbitCount (face ν θ)+(orbitCount ν+orbitCount θ) := by
  have h := Fintype.card_congr (faceEquiv ν θ sign)
  simpa only [Fintype.card_sum,orbitCount,Cycles,FaceLabel] using h

#print axioms faceEquiv
#print axioms face_count
end SourceCountingReduction.CNFOrderedRibbon
