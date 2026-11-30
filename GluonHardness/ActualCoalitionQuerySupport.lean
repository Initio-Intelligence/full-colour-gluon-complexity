import GluonHardness.ActualCoalitionEvaluatorRuntime

/-! Actual nonadaptive query support. No probability or amplification claim is
made here: equality on the listed physical queries suffices for equal output. -/
namespace SourceCountingReduction.ActualCoalitionQuerySupport
open RationalInterpolationRuntime ActualCoalitionEvaluator
open Turing.MultiTapeTM
set_option maxHeartbeats 2000000
attribute [local irreducible] EncodedCoalition.compile EncodedSubdivision.compile
  ActualCoalitionParameters.decide ActualPrimalRecovery.recover EncodedPrimalQueries.compile

def primalQueries (x : ActualPrimalEvaluator.Input) : List SharedPhysicalQuery.Query :=
  (EncodedPrimalQueries.compile x.1).flatten.flatten

def sampleQueries (g : EncodedCoalition.Output) (j : Nat) : List SharedPhysicalQuery.Query :=
  primalQueries (physicalInput (sampleGraph g j))

def queries (x : Input) : List SharedPhysicalQuery.Query :=
  let g := EncodedCoalition.compile x.1
  ((List.range (ActualClassedRecovery.sampleCount g.2.1.length)).map (sampleQueries g)).flatten

theorem primal_congr (x : ActualPrimalEvaluator.Input)
    (f h : SharedPhysicalQuery.Query → Fraction)
    (he : ∀ q ∈ primalQueries x, f q=h q) :
    ActualPrimalEvaluator.recover f x=ActualPrimalEvaluator.recover h x := by
  unfold ActualPrimalEvaluator.recover
  apply congrArg ActualPrimalRecovery.recover
  apply congrArg (fun r => (x,r))
  unfold ActualPrimalEvaluator.replies
  apply List.map_congr_left
  intro family hfamily
  apply List.map_congr_left
  intro row hrow
  apply List.map_congr_left
  intro q hq
  exact he q (by simp only [primalQueries,List.mem_flatten]; exact ⟨row,⟨family,hfamily,hrow⟩,hq⟩)

theorem decide_congr (x : Input) (f h : SharedPhysicalQuery.Query → Fraction)
    (he : ∀ q ∈ queries x, f q=h q) : ActualCoalitionEvaluator.decide f x=ActualCoalitionEvaluator.decide h x := by
  unfold ActualCoalitionEvaluator.decide
  apply congrArg ActualCoalitionParameters.decide
  apply congrArg (fun a => ((x.1.1,x.2),((EncodedCoalition.compile x.1).2.2.1,a)))
  unfold answers
  apply List.map_congr_left
  intro j hj
  unfold count
  congr 1
  apply primal_congr
  intro q hq
  apply he q
  simp only [queries,List.mem_flatten,List.mem_map]
  exact ⟨sampleQueries (EncodedCoalition.compile x.1) j,⟨j,hj,rfl⟩,hq⟩

@[fun_prop] theorem primalQueries_polytime : ComputableInPolyTime primalQueries
    ActualPrimalEvaluatorRuntime.inputEncoding (encList SharedPhysicalQueryRuntime.queryEncoding) := by
  unfold primalQueries
  have hc := PrimalQueryRuntime.compile_polytime.comp
    (show ComputableInPolyTime (fun x : ActualPrimalEvaluator.Input => x.1)
      ActualPrimalEvaluatorRuntime.inputEncoding PrimalQueryRuntime.inputEncoding by fun_prop)
  exact (ComputableInPolyTime.of_tidy (ComputableTidilyInPolyTime.flatten SharedPhysicalQueryRuntime.queryEncoding)).comp
    ((ComputableInPolyTime.of_tidy (ComputableTidilyInPolyTime.flatten (encList SharedPhysicalQueryRuntime.queryEncoding))).comp hc)

@[fun_prop] theorem sampleQueries_polytime : ComputableInPolyTime
    (fun p : EncodedCoalition.Output × Nat => sampleQueries p.1 p.2)
    ActualCoalitionEvaluatorRuntime.sampleEncoding (encList SharedPhysicalQueryRuntime.queryEncoding) :=
  primalQueries_polytime.comp
    (ActualCoalitionEvaluatorRuntime.physicalInput_polytime.comp
      ActualCoalitionEvaluatorRuntime.sampleGraph_polytime)

theorem queries_polytime : ComputableInPolyTime queries
    ActualCoalitionEvaluatorRuntime.inputEncoding (encList SharedPhysicalQueryRuntime.queryEncoding) := by
  have hmap : ComputableInPolyTime (fun g : EncodedCoalition.Output =>
      (List.range (ActualClassedRecovery.sampleCount g.2.1.length)).map (sampleQueries g))
      EncodedCoalitionRuntime.outputEncoding (encList (encList SharedPhysicalQueryRuntime.queryEncoding)) := by
    apply ComputableInPolyTime.mapWithInput (encA := encUnary)
    · fun_prop
    · exact sampleQueries_polytime
  have hg := EncodedCoalitionRuntime.compile_polytime.comp
    (show ComputableInPolyTime (fun x : Input => x.1)
      ActualCoalitionEvaluatorRuntime.inputEncoding EncodedCoalitionRuntime.inputEncoding by fun_prop)
  exact (ComputableInPolyTime.of_tidy (ComputableTidilyInPolyTime.flatten SharedPhysicalQueryRuntime.queryEncoding)).comp (hmap.comp hg)

#print axioms primal_congr
#print axioms decide_congr
#print axioms queries_polytime
end SourceCountingReduction.ActualCoalitionQuerySupport
