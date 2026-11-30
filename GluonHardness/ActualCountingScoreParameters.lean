import GluonHardness.ActualClassedScoreEvaluator
import GluonHardness.ActualCoalitionParametersRuntime
import GluonHardness.ActualCoalitionParametersSemantics
import GluonHardness.CountingGlobalScoreCount

/-! Executed score-query parameters for the literal global counting graph.
Graph data is an intermediate compiler output; the physical evaluator receives
only the existing physical queries. Runtime charges all sizes in unary. -/
namespace SourceCountingReduction.ActualCountingScoreParameters
open Turing.MultiTapeTM RationalInterpolationRuntime ActualClassedRecovery
open CountingGlobalGraphCore
set_option maxHeartbeats 1000000
abbrev Sizes := Nat × Nat × Nat × Nat
abbrev sizesEncoding := encPair encUnary (encPair encUnary (encPair encUnary encUnary))
abbrev Input := Sizes × EncodedCoalition.Output
abbrev inputEncoding := encPair sizesEncoding EncodedCoalitionRuntime.outputEncoding

def weightBound (N : Nat) : Nat := 8*(N+1)
def target (N M r k : Nat) : Nat := (N+1)*(12*N+16*M+16*r*M)+k

def prepare (x : Input) : ActualClassedScoreEvaluator.Input :=
  ((x.2,(ActualCoalitionParameters.weights x.1.1,weightBound x.1.1)),
    x.2.2.1.length*weightBound x.1.1+target x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2)

def count (f : SharedPhysicalQuery.Query → Fraction) (x : Input) : Nat :=
  ActualClassedScoreEvaluator.count f (prepare x)
def queries (x : Input) : List SharedPhysicalQuery.Query := ActualClassedScoreEvaluator.queries (prepare x)

@[fun_prop] theorem prepare_polytime : ComputableInPolyTime prepare inputEncoding
    ActualClassedScoreEvaluator.inputEncoding := by
  unfold prepare target weightBound
  fun_prop

theorem count_polytime (f : SharedPhysicalQuery.Query → Fraction)
    (hf : ComputableInPolyTime f SharedPhysicalQueryRuntime.queryEncoding fractionEncoding) :
    ComputableInPolyTime (count f) inputEncoding encNat :=
  (ActualClassedScoreEvaluator.count_polytime f hf).comp prepare_polytime

@[fun_prop] theorem queries_polytime : ComputableInPolyTime queries inputEncoding
    (encList SharedPhysicalQueryRuntime.queryEncoding) :=
  ActualClassedScoreEvaluator.queries_polytime.comp prepare_polytime

theorem weights_eq (N : Nat) : tupleEquiv Int (ActualCoalitionParameters.weights N)=
    CountingWheelGraph.weights ((N+1 : Nat) : Int) := by
  rw [ActualCoalitionParametersSemantics.weights_eq]
  rfl

theorem weights_bound (N : Nat) : ∀i,
    -(weightBound N : Int)≤tupleEquiv Int (ActualCoalitionParameters.weights N) i ∧
    tupleEquiv Int (ActualCoalitionParameters.weights N) i≤(weightBound N : Int) := by
  rw [weights_eq]
  intro i
  fin_cases i <;> simp [CountingWheelGraph.weights,weightBound] <;> omega

theorem weights_nonzero (N : Nat) : ∀i,tupleEquiv Int (ActualCoalitionParameters.weights N) i≠0 := by
  rw [ActualCoalitionParametersSemantics.weights_eq]
  exact CoalitionWeightClasses.weights_ne_zero _ (by simp [ActualCoalitionParameters.coefficient])

theorem target_value (N M r k : Nat) : (target N M r k : Int)=
    ((N+1 : Nat) : Int)*CountingGlobalGraphSeparation.baseline N M r+k := by
  simp only [target,CountingGlobalGraphSeparation.baseline,Nat.cast_add,Nat.cast_mul,
    Nat.cast_ofNat,Nat.cast_one]
  ring

theorem count_correct_local {N M : Nat}
    (ι : (Fin M × Fin 2) ≃ (Fin N × Fin 3)) (r : Nat) (hr : 0<r) (k : Nat)
    (R : VariableSubdivision.GraphRibbon (graph ι r hr)) (he : 0<edgeCount N M r)
    (f : SharedPhysicalQuery.Query → Fraction)
    (hf : ∀q∈queries ((N,M,r,k),ActualCoalitionEvaluatorSemantics.data (graph ι r hr) (classes r) R),
      PhysicalAccuracyExtension.Accurate q (f q)) :
    count f ((N,M,r,k),ActualCoalitionEvaluatorSemantics.data (graph ι r hr) (classes r) R)=
      CountingGlobalScoreCount.scoreCount ι r hr ((N+1 : Nat) : Int) k := by
  have hl : (ActualCoalitionEvaluatorSemantics.data (graph ι r hr) (classes r) R).2.1.length=
      edgeCount N M r := by
    simp [ActualCoalitionEvaluatorSemantics.data,EncodedSubdivisionEnumeration.edgeValues]
  unfold count prepare
  rw [hl]
  have h := ActualClassedScoreEvaluator.count_correct_local (graph ι r hr) (classes r) R he
    (ActualCoalitionParameters.weights N) (weightBound N)
    (edgeCount N M r*weightBound N+target N M r k) (weights_bound N) (weights_nonzero N) f
    (by simpa only [queries,prepare,hl] using hf)
  rw [weights_eq] at h
  simpa only [Nat.cast_add,Nat.cast_mul,add_sub_cancel_left,target_value,CountingGlobalScoreCount.scoreCount] using h

theorem count_sample_local {N M : Nat}
    (ι : (Fin M × Fin 2) ≃ (Fin N × Fin 3)) (r : Nat) (hr : 0<r) (k : Nat)
    (R : VariableSubdivision.GraphRibbon (graph ι r hr)) (he : 0<edgeCount N M r)
    (f : SharedPhysicalQuery.Query → Fraction)
    (hf : ∀q∈queries ((N,M,r,k),ActualCoalitionEvaluatorSemantics.data (graph ι r hr) (classes r) R),
      PhysicalAccuracyExtension.Accurate q (f q)) :
    (count f ((N,M,r,k),ActualCoalitionEvaluatorSemantics.data (graph ι r hr) (classes r) R) : Rat)=
      CountingNetworkSamples.sample (CountingGlobalColorFiber.wheelBoundary ι) k r := by
  rw [count_correct_local ι r hr k R he f hf]
  exact CountingGlobalScoreCount.count_eq_sample ι r hr _ (by simp) k

#print axioms prepare_polytime
#print axioms count_correct_local
#print axioms count_sample_local
end SourceCountingReduction.ActualCountingScoreParameters
