import GluonHardness.SourcePlanarOneInThree

/-! Logical clause replacement for the independent-set source route.
This file does not assert that its incidence drawing is planar. -/
namespace SourceCountingReduction.ExactOneToOrdinarySAT
open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM

def flip (a : Literal Nat) : Literal Nat := (a.1,!a.2)

def clause (c : Clause Nat) : CNF Nat :=
  let a := c[0]?.getD (0,false)
  let b := c[1]?.getD (0,false)
  let d := c[2]?.getD (0,false)
  [c,[flip a,flip b],[flip b,flip d],[flip d,flip a]]

def compile (φ : CNF Nat) : CNF Nat := φ.flatMap clause

theorem clause_eval (c : Clause Nat) (hc : c.length=3) (σ : Nat → Bool) :
    (clause c).eval σ=c.evalOne σ := by
  obtain ⟨a,b,d,rfl⟩ := List.length_eq_three.mp hc
  rcases a with ⟨a,sa⟩
  rcases b with ⟨b,sb⟩
  rcases d with ⟨d,sd⟩
  cases ha : σ a <;> cases hb : σ b <;> cases hd : σ d <;>
    cases sa <;> cases sb <;> cases sd <;>
    simp [clause,flip,CNF.eval,Clause.eval,Clause.evalOne,Literal.eval,ha,hb,hd]

theorem compile_eval (φ : CNF Nat) (hφ : ∀ c∈φ,c.length=3) (σ : Nat → Bool) :
    (compile φ).eval σ=φ.evalOne σ := by
  apply Bool.eq_iff_iff.mpr
  rw [compile,CNF.eval_flatMap_eq_true_iff,CNF.evalOne_eq_true_iff]
  exact forall_congr' (fun c => imp_congr_right (fun hc => by rw [clause_eval c (hφ c hc) σ]))

theorem satisfiable_iff (φ : CNF Nat) (hφ : ∀ c∈φ,c.length=3) :
    (compile φ).Satisfiable ↔ φ.OneSatisfiable := by
  unfold CNF.Satisfiable CNF.OneSatisfiable
  simp only [compile_eval φ hφ]

theorem output_clause_length (φ : CNF Nat) (hφ : ∀ c∈φ,c.length=3)
    (d : Clause Nat) (hd : d∈compile φ) : d.length=2 ∨ d.length=3 := by
  obtain ⟨c,hc,hd⟩ := List.mem_flatMap.mp hd
  simp only [clause,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with h | h | h | h
  · rw [h]
    exact Or.inr (hφ c hc)
  · rw [h]; exact Or.inl rfl
  · rw [h]; exact Or.inl rfl
  · rw [h]; exact Or.inl rfl

#print axioms clause_eval
#print axioms compile_eval
#print axioms satisfiable_iff
#print axioms output_clause_length

abbrev literalEncoding := encPair encNat encBool
abbrev clauseEncoding := encList literalEncoding

@[fun_prop] theorem flip_polytime : ComputableInPolyTime flip literalEncoding literalEncoding := by
  unfold flip
  fun_prop

@[fun_prop] theorem clause_polytime : ComputableInPolyTime clause clauseEncoding encCNF := by
  unfold clause
  simp only [← List.getD_eq_getElem?_getD]
  fun_prop

theorem compile_polytime : ComputableInPolyTime compile encCNF encCNF := by
  unfold compile
  fun_prop

/-- Compose with the already checked drawn exact-one source compiler. This
only asserts logical correctness/runtime, not a drawing for the new clauses. -/
def fromSAT (φ : CNF Nat) : CNF Nat := compile (SourceCountingReduction.compile φ).1

theorem fromSAT_satisfiable (φ : CNF Nat) : (fromSAT φ).Satisfiable ↔ φ.Satisfiable := by
  rw [fromSAT,satisfiable_iff _ (fun c hc => ((SourceCountingReduction.syntax_compile φ).1 c hc).1)]
  rw [← CNF.oneModelCount_pos_iff,SourceCountingReduction.count_compile]
  exact CNF.modelCount_pos_iff

theorem fromSAT_polytime : ComputableInPolyTime fromSAT encCNF encCNF := by
  have h := compile_polytime.comp
    ((ComputableInPolyTime.fst _ _).comp SourceCountingReduction.computableInPolyTime_compile)
  exact h

#print axioms compile_polytime
#print axioms fromSAT_satisfiable
#print axioms fromSAT_polytime
end SourceCountingReduction.ExactOneToOrdinarySAT
