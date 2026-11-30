import GluonHardness.CNFVariableRibbonFaces

/-! Each occurrence-successor cycle is exactly one connected component of the
variable disk graph, including singleton cycles with two parallel cycle edges. -/
noncomputable section
namespace SourceCountingReduction.CNFVariableRibbon
open CoalitionRibbonSplice CombinatorialMap.EdgeInsertion ClauseRibbon

theorem component_local {O : Nat} (ν : Equiv.Perm (Fin O)) (sign : Fin O → Bool)
    (d : Darts O) :
    pairMk (rotation ν sign) flip d=pairMk (rotation ν sign) flip (inside d.1) := by
  rcases d with ⟨o,i⟩
  have h1 : pairMk (rotation ν sign) flip (o,1)=pairMk (rotation ν sign) flip (o,0) := by
    simpa [flip] using (pair_edge (rotation ν sign) flip (o,0)).symm
  have h2 : pairMk (rotation ν sign) flip (o,2)=pairMk (rotation ν sign) flip (o,0) := by
    have h := pair_rotation (rotation ν sign) flip (o,2)
    simpa [rotation,rotate] using h.trans h1
  have h3 : pairMk (rotation ν sign) flip (o,3)=pairMk (rotation ν sign) flip (o,0) := by
    have h : pairMk (rotation ν sign) flip (o,3)=pairMk (rotation ν sign) flip (o,2) := by
      simpa [flip] using (pair_edge (rotation ν sign) flip (o,2)).symm
    exact h.trans h2
  have h4 : pairMk (rotation ν sign) flip (o,4)=pairMk (rotation ν sign) flip (o,0) := by
    have h := pair_rotation (rotation ν sign) flip (o,4)
    cases hs : sign o
    · have hh : pairMk (rotation ν sign) flip (o,4)=pairMk (rotation ν sign) flip (o,2) := by
        simpa [rotation,rotate,hs] using h
      exact hh.trans h2
    · simpa [rotation,rotate,hs] using h
  have h5 : pairMk (rotation ν sign) flip (o,5)=pairMk (rotation ν sign) flip (o,0) := by
    have h : pairMk (rotation ν sign) flip (o,5)=pairMk (rotation ν sign) flip (o,4) := by
      simpa [flip] using (pair_edge (rotation ν sign) flip (o,4)).symm
    exact h.trans h4
  fin_cases i
  · rfl
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5

theorem component_successor {O : Nat} (ν : Equiv.Perm (Fin O)) (sign : Fin O → Bool)
    (o : Fin O) : pairMk (rotation ν sign) flip (inside (ν o))=
      pairMk (rotation ν sign) flip (inside o) := by
  have h : pairMk (rotation ν sign) flip (inside (ν o))=
      pairMk (rotation ν sign) flip (o,3) := by
    simpa [inside,rotation,rotate] using pair_rotation (rotation ν sign) flip (ν o,0)
  exact h.trans (component_local ν sign (o,3))

theorem component_of_sameCycle {O : Nat} (ν : Equiv.Perm (Fin O)) (sign : Fin O → Bool)
    {a b : Fin O} (h : ν.SameCycle a b) :
    pairMk (rotation ν sign) flip (inside a)=pairMk (rotation ν sign) flip (inside b) := by
  obtain ⟨k,rfl⟩ := h.exists_nat_pow_eq
  have hp (k : Nat) : pairMk (rotation ν sign) flip (inside ((ν^k) a))=
      pairMk (rotation ν sign) flip (inside a) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ',Equiv.Perm.mul_apply,component_successor,ih]
  exact (hp k).symm

def componentEquiv {O : Nat} (ν : Equiv.Perm (Fin O)) (sign : Fin O → Bool) :
    PairComponents (rotation ν sign) flip ≃ Cycles ν where
  toFun := Quot.lift (fun d => cycleMk ν d.1) (by
    rintro ⟨o,i⟩ y (rfl|rfl)
    · fin_cases i <;> simp [rotation,rotate] <;> split_ifs <;> simp_all
    · fin_cases i <;> simp [flip])
  invFun := Quotient.lift (fun o => pairMk (rotation ν sign) flip (inside o))
    (fun _ _ h => component_of_sameCycle ν sign h)
  left_inv q := by
    induction q using Quot.ind with
    | mk d => exact (component_local ν sign d).symm
  right_inv q := by
    induction q using Quotient.ind with
    | _ o => rfl

theorem component_count {O : Nat} (ν : Equiv.Perm (Fin O)) (sign : Fin O → Bool) :
    Fintype.card (PairComponents (rotation ν sign) flip)=orbitCount ν :=
  Fintype.card_congr (componentEquiv ν sign)

theorem genus_zero {O : Nat} (ν : Equiv.Perm (Fin O)) (sign : Fin O → Bool) :
    (orbitCount (rotation ν sign) : Int)-(3*O : Int)+orbitCount (boundary ν sign)=
      2*Fintype.card (PairComponents (rotation ν sign) flip) := by
  rw [vertex_cycles,face_count,component_count]
  push_cast
  ring

#print axioms componentEquiv
#print axioms component_count
#print axioms genus_zero
end SourceCountingReduction.CNFVariableRibbon
