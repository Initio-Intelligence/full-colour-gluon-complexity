import GluonHardness.ExactOneToOrdinarySAT

/-! Exact assignment and clause-witness multiplicities of the unchanged
four-clause compiler. These identities precede the independent-set bijection. -/
namespace SourceCountingReduction.ExactOneToOrdinarySATCounting
open Cslib.Logic.PL ExactOneToOrdinarySAT
attribute [local irreducible] SourceCountingReduction.compile

theorem mem_clause_vars (c : Clause Nat) (hc : c.length=3) (v : Nat) :
    v∈(clause c).vars ↔ v∈c.map Prod.fst := by
  obtain ⟨a,b,d,rfl⟩ := List.length_eq_three.mp hc
  simp [clause,ExactOneToOrdinarySAT.flip,CNF.vars]
  tauto

theorem mem_compile_vars (φ : CNF Nat) (hφ : ∀c∈φ,c.length=3) (v : Nat) :
    v∈(ExactOneToOrdinarySAT.compile φ).vars ↔ v∈φ.vars := by
  induction φ with
  | nil => simp [ExactOneToOrdinarySAT.compile,CNF.vars]
  | cons c φ ih =>
    have hc := hφ c (by simp)
    have hp : ∀d∈φ,d.length=3 := fun d hd=>hφ d (by simp [hd])
    have hh := mem_clause_vars c hc v
    simp only [ExactOneToOrdinarySAT.compile,List.flatMap_cons,CNF.vars,List.map_append,List.flatten_append,
      List.flatten_cons,List.mem_append] at *
    exact or_congr hh (ih hp)

theorem modelCount_compile (φ : CNF Nat) (hφ : ∀c∈φ,c.length=3) :
    (ExactOneToOrdinarySAT.compile φ).modelCount=φ.oneModelCount := by
  classical
  let f : (Nat → Bool) → (φ.vars.toFinset → Bool) := fun σ v=>σ v.val
  let P : (φ.vars.toFinset → Bool) → Prop := fun τ=>∃σ,CNF.evalOne σ φ=true ∧ f σ=τ
  have hf (σ τ : Nat → Bool) : f σ=f τ ↔ ∀v∈φ.vars,σ v=τ v := by
    constructor
    · intro h v hv
      exact congrFun h ⟨v,List.mem_toFinset.mpr hv⟩
    · intro h
      funext v
      exact h v.val (List.mem_toFinset.mp v.property)
  have h1 := CNF.oneModelCount_eq_card_filter (φ:=φ) f P
    (fun σ τ _ _=>hf σ τ) (fun _=>Iff.rfl)
  have h2 := CNF.modelCount_eq_card_filter (φ:=ExactOneToOrdinarySAT.compile φ) f P
    (fun σ τ _ _=>by simpa only [mem_compile_vars φ hφ] using hf σ τ)
    (fun i=>by simp only [P,compile_eval φ hφ])
  exact h2.trans h1.symm

theorem modelCount_fromSAT (φ : CNF Nat) : (fromSAT φ).modelCount=Cslib.Complexity.SharpSAT φ :=
  (modelCount_compile _ (fun c hc=>((syntax_compile φ).1 c hc).1)).trans (count_compile φ)

def witnessWeight (φ : CNF Nat) (σ : Nat → Bool) : Nat :=
  (φ.map (fun c=>c.countP (Literal.eval σ))).prod

def trueCount (φ : CNF Nat) (σ : Nat → Bool) : Nat :=
  (φ.map (fun c=>c.countP (Literal.eval σ))).sum

def falseCount (φ : CNF Nat) (σ : Nat → Bool) : Nat :=
  (φ.map (fun c=>c.countP (fun l=>!Literal.eval σ l))).sum

theorem flip_eval (σ : Nat → Bool) (a : Literal Nat) :
    Literal.eval σ (ExactOneToOrdinarySAT.flip a)=!Literal.eval σ a := by
  rcases a with ⟨v,b⟩
  cases b <;> cases h : σ v <;> simp [ExactOneToOrdinarySAT.flip,Literal.eval,h]

theorem witnessWeight_clause (c : Clause Nat) (hc : c.length=3) (σ : Nat → Bool) :
    witnessWeight (clause c) σ=if c.evalOne σ then 2 else 0 := by
  obtain ⟨a,b,d,rfl⟩ := List.length_eq_three.mp hc
  cases ha : Literal.eval σ a <;> cases hb : Literal.eval σ b <;> cases hd : Literal.eval σ d <;>
    simp [witnessWeight,clause,Clause.evalOne,flip_eval,ha,hb,hd]

theorem trueCount_clause (c : Clause Nat) (hc : c.length=3) (σ : Nat → Bool)
    (hs : c.evalOne σ=true) : trueCount (clause c) σ=5 := by
  obtain ⟨a,b,d,rfl⟩ := List.length_eq_three.mp hc
  cases ha : Literal.eval σ a <;> cases hb : Literal.eval σ b <;> cases hd : Literal.eval σ d <;>
    simp_all [trueCount,clause,Clause.evalOne,flip_eval]

theorem falseCount_clause (c : Clause Nat) (hc : c.length=3) (σ : Nat → Bool)
    (hs : c.evalOne σ=true) : falseCount (clause c) σ=4 := by
  obtain ⟨a,b,d,rfl⟩ := List.length_eq_three.mp hc
  cases ha : Literal.eval σ a <;> cases hb : Literal.eval σ b <;> cases hd : Literal.eval σ d <;>
    simp_all [falseCount,clause,Clause.evalOne,flip_eval]

theorem witnessWeight_compile (φ : CNF Nat) (hφ : ∀c∈φ,c.length=3) (σ : Nat → Bool) :
    witnessWeight (ExactOneToOrdinarySAT.compile φ) σ=if CNF.evalOne σ φ then 2^φ.length else 0 := by
  induction φ with
  | nil => simp [ExactOneToOrdinarySAT.compile,witnessWeight]
  | cons c φ ih =>
    have hc := hφ c (by simp)
    have hp : ∀d∈φ,d.length=3 := fun d hd=>hφ d (by simp [hd])
    have hw : witnessWeight (ExactOneToOrdinarySAT.compile (c::φ)) σ=witnessWeight (clause c) σ*witnessWeight (ExactOneToOrdinarySAT.compile φ) σ := by
      simp [ExactOneToOrdinarySAT.compile,witnessWeight,List.map_append,List.prod_append]
    rw [hw,witnessWeight_clause c hc σ,ih hp]
    cases hcE : c.evalOne σ <;> cases hpE : CNF.evalOne σ φ <;> simp [hcE,hpE,pow_succ,Nat.mul_comm]

theorem literalCounts_compile (φ : CNF Nat) (hφ : ∀c∈φ,c.length=3) (σ : Nat → Bool)
    (hs : CNF.evalOne σ φ=true) :
    trueCount (ExactOneToOrdinarySAT.compile φ) σ=5*φ.length ∧ falseCount (ExactOneToOrdinarySAT.compile φ) σ=4*φ.length := by
  induction φ with
  | nil => simp [ExactOneToOrdinarySAT.compile,trueCount,falseCount]
  | cons c φ ih =>
    have hc := hφ c (by simp)
    have hp : ∀d∈φ,d.length=3 := fun d hd=>hφ d (by simp [hd])
    have hsc := (CNF.evalOne_eq_true_iff σ (c::φ)).mp hs c (by simp)
    have hsp : CNF.evalOne σ φ=true := (CNF.evalOne_eq_true_iff σ φ).mpr
      (fun d hd=>(CNF.evalOne_eq_true_iff σ (c::φ)).mp hs d (by simp [hd]))
    have ih := ih hp hsp
    have ht := trueCount_clause c hc σ hsc
    have hf := falseCount_clause c hc σ hsc
    simp only [ExactOneToOrdinarySAT.compile,List.flatMap_cons,trueCount,falseCount,List.map_append,List.sum_append,
      List.length_cons] at *
    omega

#print axioms modelCount_compile
#print axioms witnessWeight_compile
#print axioms literalCounts_compile
end SourceCountingReduction.ExactOneToOrdinarySATCounting
