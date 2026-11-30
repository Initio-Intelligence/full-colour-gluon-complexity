import GluonHardness.CoalitionGraphCompiler

/-! Exact decision equivalence for the actual fixed-64 weighted graph compiler.
This does not assert planarity preservation or source NP-completeness. -/
namespace CoalitionGraphCompiler
open CoalitionLocalGadget
open scoped BigOperators

theorem threshold_equivalence {N M : Nat} (left right : Fin M → Fin N)
    (lp rp : Fin M → Fin 3) (C K : Int) (hC : (N : Int)<C) (hK : 0≤K) :
    (∃ c : Vertex N M → Fin 64,
      C*(3*(N : Int)+16*(M : Int))+K≤score (compile left right lp rp C) c) ↔
    (∃ s : Fin N → Bool,
      (∀ j,¬(s (left j)=true ∧ s (right j)=true)) ∧
      K≤∑ i : Fin N,if s i then (1 : Int) else 0) := by
  constructor
  · rintro ⟨c,hc⟩
    let v := fun i => c∘wheelNode i
    let e := fun j => c∘edgeNode left right lp rp j
    have hc' : C*(3*(N : Int)+16*(M : Int))+K≤globalScore v e C := by
      simpa only [compile_score] using hc
    have hC0 : 0<C := lt_of_le_of_lt (Int.natCast_nonneg N) hC
    have hb : globalBase v e=3*(N : Int)+16*(M : Int) := by
      apply global_high_base v e C hC0
      linarith
    let s : Fin N → Bool := fun i => decide (c (wheelNode i 0)=c (wheelNode i 1))
    refine ⟨s,?_,?_⟩
    · intro j
      simpa [s] using compiled_independent left right lp rp c hb j
    · have hbonus : globalBonus v=∑ i : Fin N,if s i then (1 : Int) else 0 := by
        simp [globalBonus,v,s,eqWeight,Function.comp_def]
      unfold globalScore at hc'
      rw [hb,hbonus] at hc'
      linarith
  · rintro ⟨s,hs,hk⟩
    refine ⟨witness s left right lp rp,?_⟩
    rw [witness_score s left right lp rp C hs]
    linarith

#print axioms threshold_equivalence
end CoalitionGraphCompiler
