import GluonHardness.ClauseRibbonOrbit

noncomputable section
namespace SourceCountingReduction.ClauseRibbon
open CombinatorialMap.EdgeInsertion
variable {O : Type*} [Fintype O] [DecidableEq O]

def incidenceLabel (ν θ : Equiv.Perm O) (d : O × Fin 2) : Cycles ν ⊕ Cycles θ :=
  if d.2=0 then .inl (cycleMk ν d.1) else .inr (cycleMk θ d.1)
def incidenceRep (ν θ : Equiv.Perm O) : Cycles ν ⊕ Cycles θ → O × Fin 2
  | .inl q => (q.out,0)
  | .inr q => (q.out,1)

def incidenceEquiv (ν θ : Equiv.Perm O) : Cycles (incidenceRotation ν θ) ≃ Cycles ν ⊕ Cycles θ :=
  orbitLabelEquiv _ (incidenceLabel ν θ) (incidenceRep ν θ)
    (by rintro ⟨o,s⟩; fin_cases s <;> simp [incidenceLabel,incidenceRotation])
    (by
      intro x
      rcases x with q|q
      · simpa [incidenceRep,incidenceLabel,cycleMk] using congrArg Sum.inl (Quotient.out_eq q)
      · simpa [incidenceRep,incidenceLabel,cycleMk] using congrArg Sum.inr (Quotient.out_eq q))
    (by
      rintro ⟨o,s⟩
      fin_cases s
      · exact sameCycle_map ν (incidenceRotation ν θ) (fun o=>(o,0))
          (by intro o; simp [incidenceRotation]) (cycle_out ν o)
      · exact sameCycle_map θ (incidenceRotation ν θ) (fun o=>(o,1))
          (by intro o; simp [incidenceRotation]) (cycle_out θ o))

theorem incidence_count (ν θ : Equiv.Perm O) :
    orbitCount (incidenceRotation ν θ)=orbitCount ν+orbitCount θ := by
  have h := Fintype.card_congr (incidenceEquiv ν θ)
  simpa only [Fintype.card_sum,orbitCount,Cycles] using h

theorem variableFan_three (ν : Equiv.Perm O) (o : O) :
    ((variableFan ν)^3) (o,0)=(ν o,0) := by
  simp [pow_succ,Equiv.Perm.mul_apply,variableFan]

theorem variableFan_reaches (ν : Equiv.Perm O) (o : O) (j : Fin 3) :
    (variableFan ν).SameCycle (Quotient.out (cycleMk ν o),0) (o,j) := by
  have h0 : (variableFan ν).SameCycle (Quotient.out (cycleMk ν o),0) (o,0) :=
    (sameCycle_map ν ((variableFan ν)^3) (fun o=>(o,0))
      (fun o=>(variableFan_three ν o).symm) (cycle_out ν o)).of_pow
  have h1 : (variableFan ν).SameCycle (o,0) (o,1) := by
    simpa [variableFan] using (Equiv.Perm.SameCycle.refl (variableFan ν) (o,0)).apply_right
  have h2 : (variableFan ν).SameCycle (o,0) (o,2) := by
    have hh := (Equiv.Perm.SameCycle.refl (variableFan ν) (o,2)).apply_right
    simpa [variableFan] using hh.symm
  fin_cases j
  · exact h0
  · exact h0.trans h1
  · exact h0.trans h2

def variableFanEquiv (ν : Equiv.Perm O) : Cycles (variableFan ν) ≃ Cycles ν :=
  orbitLabelEquiv _ (fun d=>cycleMk ν d.1) (fun q=>(q.out,0))
    (by rintro ⟨o,j⟩; fin_cases j <;> simp [variableFan])
    (fun q=>Quotient.out_eq q) (fun d=>variableFan_reaches ν d.1 d.2)

theorem variableFan_count (ν : Equiv.Perm O) : orbitCount (variableFan ν)=orbitCount ν :=
  Fintype.card_congr (variableFanEquiv ν)

def clauseLabel (θ : Equiv.Perm O) (d : O × Fin 3) : Cycles θ ⊕ O :=
  ![Sum.inl (cycleMk θ d.1),Sum.inr d.1,Sum.inr (θ d.1)] d.2
def clauseRep (θ : Equiv.Perm O) : Cycles θ ⊕ O → O × Fin 3
  | .inl q => (q.out,0)
  | .inr o => (o,1)

theorem clauseRep_reaches (θ : Equiv.Perm O) (o : O) (j : Fin 3) :
    (clauseFan θ).SameCycle (clauseRep θ (clauseLabel θ (o,j))) (o,j) := by
  fin_cases j
  · exact sameCycle_map θ (clauseFan θ) (fun o=>(o,0))
      (by intro o; simp [clauseFan]) (cycle_out θ o)
  · exact Equiv.Perm.SameCycle.refl _ _
  · simpa [clauseRep,clauseLabel,clauseFan] using
      (Equiv.Perm.SameCycle.refl (clauseFan θ) (θ o,1)).apply_right

def clauseFanEquiv (θ : Equiv.Perm O) : Cycles (clauseFan θ) ≃ Cycles θ ⊕ O :=
  orbitLabelEquiv _ (clauseLabel θ) (clauseRep θ)
    (by rintro ⟨o,j⟩; fin_cases j <;> simp [clauseLabel,clauseFan])
    (by
      intro x
      rcases x with q|o
      · simpa [clauseRep,clauseLabel,cycleMk] using congrArg Sum.inl (Quotient.out_eq q)
      · rfl)
    (fun d=>clauseRep_reaches θ d.1 d.2)

theorem clauseFan_count (θ : Equiv.Perm O) : orbitCount (clauseFan θ)=orbitCount θ+Fintype.card O := by
  have h := Fintype.card_congr (clauseFanEquiv θ)
  simpa only [Fintype.card_sum,orbitCount,Cycles] using h

theorem vertex_count (ν θ : Equiv.Perm O) :
    orbitCount (expandedRotation ν θ)=orbitCount (incidenceRotation ν θ)+Fintype.card O := by
  rw [expandedRotation,incidence_count,incidence_count,variableFan_count,clauseFan_count]
  omega

#print axioms incidenceEquiv
#print axioms variableFanEquiv
#print axioms clauseFanEquiv
#print axioms vertex_count
end SourceCountingReduction.ClauseRibbon
