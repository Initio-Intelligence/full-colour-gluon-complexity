import GluonHardness.ClauseRibbonCertificate

/-! The actual clause vertices of the expanded ribbon are exactly the four
numbered clauses emitted for each source clause, including independent local
orientation reversal. -/
noncomputable section
namespace SourceCountingReduction.ClauseRibbon
open Cslib.Logic.PL

def localClauseRep (reversed : Bool) : Fin 4 → Fin 3 × Fin 3 :=
  if reversed then ![(0,0),(0,1),(1,1),(2,1)] else ![(0,0),(1,1),(2,1),(0,1)]

theorem localClauseRep_label (reversed : Bool) (k : Fin 4) :
    expandedClause reversed (localClauseRep reversed k)=k := by
  cases reversed <;> fin_cases k <;> rfl

theorem localClauseRep_reaches (reversed : Bool) (d : Fin 3 × Fin 3) :
    (clauseFan (clauseNext reversed)).SameCycle
      (localClauseRep reversed (expandedClause reversed d)) d := by
  have hp : ∃k : Fin 3, ((clauseFan (clauseNext reversed))^k.val)
      (localClauseRep reversed (expandedClause reversed d))=d := by
    cases reversed <;> rcases d with ⟨p,j⟩ <;> fin_cases p <;> fin_cases j <;>
      decide +kernel
  obtain ⟨k,hk⟩ := hp
  simpa only [hk] using
    (Equiv.Perm.SameCycle.refl (clauseFan (clauseNext reversed))
      (localClauseRep reversed (expandedClause reversed d))).pow_right (n:=k.val)

def expandedClauseEquiv (reversed : Bool) : Cycles (clauseFan (clauseNext reversed)) ≃ Fin 4 :=
  orbitLabelEquiv _ (expandedClause reversed) (localClauseRep reversed)
    (expandedClause_step reversed) (localClauseRep_label reversed) (localClauseRep_reaches reversed)

def globalClauseOrder {n : Nat} (reversed : Fin n → Bool) : Equiv.Perm (Fin n × Fin 3) :=
  Equiv.prodCongrRight (fun c=>clauseNext (reversed c))

def globalClauseLabel {n : Nat} (reversed : Fin n → Bool)
    (d : (Fin n × Fin 3) × Fin 3) : Fin n × Fin 4 :=
  (d.1.1,expandedClause (reversed d.1.1) (d.1.2,d.2))

def globalClauseRep {n : Nat} (reversed : Fin n → Bool) (k : Fin n × Fin 4) :
    (Fin n × Fin 3) × Fin 3 :=
  ((k.1,(localClauseRep (reversed k.1) k.2).1),(localClauseRep (reversed k.1) k.2).2)

theorem globalClause_step {n : Nat} (reversed : Fin n → Bool) (c : Fin n) (d : Fin 3 × Fin 3) :
    clauseFan (globalClauseOrder reversed) ((c,d.1),d.2) =
      ((c,(clauseFan (clauseNext (reversed c)) d).1),(clauseFan (clauseNext (reversed c)) d).2) := by
  rcases d with ⟨p,j⟩
  fin_cases j <;> simp [clauseFan,globalClauseOrder,Equiv.prodCongrRight]

theorem globalClauseLabel_step {n : Nat} (reversed : Fin n → Bool)
    (d : (Fin n × Fin 3) × Fin 3) :
    globalClauseLabel reversed (clauseFan (globalClauseOrder reversed) d) =
      globalClauseLabel reversed d := by
  rcases d with ⟨⟨c,p⟩,j⟩
  rw [globalClause_step reversed c (p,j)]
  exact congrArg (fun k=>(c,k)) (expandedClause_step (reversed c) (p,j))

theorem globalClauseRep_label {n : Nat} (reversed : Fin n → Bool) (k : Fin n × Fin 4) :
    globalClauseLabel reversed (globalClauseRep reversed k)=k := by
  change (k.1,expandedClause (reversed k.1) (localClauseRep (reversed k.1) k.2))=k
  rw [localClauseRep_label]

theorem globalClauseRep_reaches {n : Nat} (reversed : Fin n → Bool)
    (d : (Fin n × Fin 3) × Fin 3) :
    (clauseFan (globalClauseOrder reversed)).SameCycle
      (globalClauseRep reversed (globalClauseLabel reversed d)) d := by
  rcases d with ⟨⟨c,p⟩,j⟩
  exact sameCycle_map (clauseFan (clauseNext (reversed c)))
    (clauseFan (globalClauseOrder reversed)) (fun d=>((c,d.1),d.2))
    (fun d=>(globalClause_step reversed c d).symm) (localClauseRep_reaches (reversed c) (p,j))

def globalClauseEquiv {n : Nat} (reversed : Fin n → Bool) :
    Cycles (clauseFan (globalClauseOrder reversed)) ≃ Fin n × Fin 4 :=
  orbitLabelEquiv _ (globalClauseLabel reversed) (globalClauseRep reversed)
    (globalClauseLabel_step reversed) (globalClauseRep_label reversed) (globalClauseRep_reaches reversed)

theorem globalClause_sameCycle_iff {n : Nat} (reversed : Fin n → Bool)
    (d e : (Fin n × Fin 3) × Fin 3) :
    (clauseFan (globalClauseOrder reversed)).SameCycle d e ↔
      globalClauseLabel reversed d=globalClauseLabel reversed e := by
  constructor
  · intro h
    exact congrArg (globalClauseEquiv reversed) (Quotient.sound h)
  · intro h
    apply Quotient.exact (s:=Equiv.Perm.SameCycle.setoid (clauseFan (globalClauseOrder reversed)))
    exact (globalClauseEquiv reversed).injective h

#print axioms globalClauseEquiv
#print axioms globalClause_sameCycle_iff
end SourceCountingReduction.ClauseRibbon
