import GluonHardness.ActualSATCubicCounting

/-! The zero-vertex source requires no physical queries. Its exact target-size
count is computed directly, then the actual #SAT multiplicity is divided out. -/
namespace SourceCountingReduction.ActualCountingEmptyBranch
open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open CNFOrderedCountingGraph CNFIndependentGraph
set_option maxHeartbeats 1000000
attribute [local irreducible] ActualSATCubicCounting.compile ActualSATCubicCounting.postprocess

def emptyCount (k : Nat) : Nat := if k=0 then 1 else 0

@[fun_prop] theorem emptyCount_polytime : ComputableInPolyTime emptyCount encUnary encNat := by
  unfold emptyCount
  fun_prop

theorem zero_count (es : List EncodedCNFIndependent.Edge) (k : Nat) :
    count 0 es k=emptyCount k := by
  classical
  have hp : ∀s : Fin 0→Bool,
      EdgeIndependent es (extend s) ∧ selectedCount 0 (extend s)=k ↔ k=0 := by
    intro s
    simp [EdgeIndependent,extend,selectedCount,eq_comm]
  unfold count Sets
  simp only [hp]
  by_cases hk : k=0 <;> simp [hk,emptyCount]

def recover (φ : CNF Nat) : Nat :=
  ActualSATCubicCounting.postprocess (φ,emptyCount (ActualSATCubicCounting.compile φ).2.2)

@[fun_prop] theorem recover_polytime : ComputableInPolyTime recover encCNF encNat := by
  have hk : ComputableInPolyTime (fun φ : CNF Nat=>(ActualSATCubicCounting.compile φ).2.2)
      encCNF encUnary :=
    (show ComputableInPolyTime (fun x : EncodedISRegularizer.Input=>x.2.2)
      ISRegularizerRuntime.inputEncoding encUnary by fun_prop).comp ActualSATCubicCounting.compile_polytime
  have harg : ComputableInPolyTime (fun φ : CNF Nat=>
      (φ,emptyCount (ActualSATCubicCounting.compile φ).2.2))
      encCNF (encPair encCNF encNat) :=
    ComputableInPolyTime.id'.prod (emptyCount_polytime.comp hk)
  exact ActualSATCubicCounting.postprocess_polytime.comp harg

theorem recover_correct (φ : CNF Nat) (hzero : (ActualSATCubicCounting.compile φ).1=0) :
    recover φ=SharpSAT φ := by
  have h := ActualSATCubicCounting.postprocess_correct φ
  rw [hzero,zero_count] at h
  exact h

#print axioms zero_count
#print axioms recover_correct
end SourceCountingReduction.ActualCountingEmptyBranch
