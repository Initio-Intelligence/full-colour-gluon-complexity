import GluonHardness.ActualCountingSATBatch
import GluonHardness.CountingGlobalRibbonGraph
import GluonHardness.CountingSATComposition

/-! The actual global planar ribbon discharges all topological premises of the
#SAT counting batch. Only equality of an executed rotation table to this
proved permutation remains as the native compiler interface. -/
noncomputable section
namespace SourceCountingReduction.CountingSATRotationBridge
open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM RationalInterpolationRuntime
open Color.MedialNetwork VariableSubdivision CountingGlobalGraphCore
open PhysicalEvaluatorPromise
set_option maxHeartbeats 1500000
attribute [local irreducible] SATPlanarCubicSource.fromSAT EncodedSATCountingBatchInput.incidence
  ActualSATCubicCounting.compile ActualCountingSATBatch.compile

def ribbon (φ : CNF Nat) (r : Nat) (hr : 0<r) :
    GraphRibbon (graph (EncodedSATCountingBatchInput.incidence φ) r hr) :=
  CountingGlobalRibbonGraph.ribbon _ r hr (EncodedSATCountingBatchInput.genus_zero φ)

/-- Exact table agreement, not a supplied output-planarity assertion. -/
def Correct (rotation : EncodedCountingGlobalGraph.Input→List Nat) : Prop :=
  ∀(φ : CNF Nat) (r : Nat) (hr : 0<r),
    rotation (EncodedCoalitionInputSemantics.input (EncodedSATCountingBatchInput.incidence φ),r)=
      Color.EncodedMedialTableSemantics.rotationTable (ribbon φ r hr).rotation

theorem length (rotation : EncodedCountingGlobalGraph.Input→List Nat) (hc : Correct rotation)
    (φ : CNF Nat) (r : Nat) (hr : 0<r) :
    (rotation (EncodedCoalitionInputSemantics.input (EncodedSATCountingBatchInput.incidence φ),r)).length=
      edgeCount (SATPlanarCubicSource.fromSAT φ).1 (SATPlanarCubicSource.fromSAT φ).2.1.length r*2 := by
  rw [hc φ r hr]
  simp only [Color.EncodedMedialTableSemantics.rotationTable,List.length_ofFn]

theorem lookup (rotation : EncodedCountingGlobalGraph.Input→List Nat) (hc : Correct rotation)
    (φ : CNF Nat) (r : Nat) (hr : 0<r)
    (d : Dart (edgeCount (SATPlanarCubicSource.fromSAT φ).1 (SATPlanarCubicSource.fromSAT φ).2.1.length r)) :
    (rotation (EncodedCoalitionInputSemantics.input (EncodedSATCountingBatchInput.incidence φ),r)).getD
      (finProdFinEquiv d).val 0=(finProdFinEquiv ((ribbon φ r hr).rotation d)).val := by
  rw [hc φ r hr]
  simp only [Color.EncodedMedialTableSemantics.rotationTable,List.getD_ofFn_of_lt _ (finProdFinEquiv d).isLt]
  change (finProdFinEquiv ((ribbon φ r hr).rotation (finProdFinEquiv.symm (finProdFinEquiv d)))).val=_
  rw [Equiv.symm_apply_apply]

theorem source_positive (φ : CNF Nat) (hn : (ActualSATCubicCounting.compile φ).1≠0) :
    0<(SATPlanarCubicSource.fromSAT φ).1 := by
  rw [ActualSATCubicCounting.compile_eq] at hn
  omega

theorem recover_correct_local (rotation : EncodedCountingGlobalGraph.Input→List Nat) (hc : Correct rotation)
    (φ : CNF Nat) (hn : (ActualSATCubicCounting.compile φ).1≠0)
    (f : SharedPhysicalQuery.Query→Fraction)
    (hf : ∀q∈ActualCountingSampleBatch.queries (ActualCountingSATBatch.compile rotation φ),
      PhysicalAccuracyExtension.Accurate q (f q)) :
    ActualCountingSampleBatch.recover f (ActualCountingSATBatch.compile rotation φ)=
      CNFOrderedCountingGraph.count (ActualSATCubicCounting.compile φ).1
        (ActualSATCubicCounting.compile φ).2.1 (ActualSATCubicCounting.compile φ).2.2 :=
  ActualCountingSATBatch.recover_correct_local φ rotation (fun i=>ribbon φ (i.val+1) (by omega))
    (source_positive φ hn) (fun i=>length rotation hc φ (i.val+1) (by omega))
    (fun i=>lookup rotation hc φ (i.val+1) (by omega)) f hf

theorem queries_within (rotation : EncodedCountingGlobalGraph.Input→List Nat) (hc : Correct rotation)
    (φ : CNF Nat) (hn : (ActualSATCubicCounting.compile φ).1≠0)
    (q : SharedPhysicalQuery.Query)
    (hq : q∈ActualCountingSampleBatch.queries (ActualCountingSATBatch.compile rotation φ)) :
    Within CountingPhysicalQueryBitPromise.bound q :=
  ActualCountingSATBatch.queries_within φ rotation (fun i=>ribbon φ (i.val+1) (by omega))
    (source_positive φ hn) (fun i=>length rotation hc φ (i.val+1) (by omega))
    (fun i=>lookup rotation hc φ (i.val+1) (by omega)) q hq

theorem SharpSAT_polytime (rotation : EncodedCountingGlobalGraph.Input→List Nat)
    (hc : Correct rotation)
    (hr : ComputableInPolyTime rotation EncodedCountingGlobalGraph.inputEncoding (encList encUnary))
    (f : SharedPhysicalQuery.Query→Fraction)
    (hf : PhysicalEvaluatorPromise.Correct CountingPhysicalQueryBitPromise.bound f)
    (ht : ComputableInPolyTime f SharedPhysicalQueryRuntime.queryEncoding fractionEncoding) :
    ComputableInPolyTime SharpSAT encCNF encNat :=
  CountingSATComposition.SharpSAT_polytime (ActualCountingSATBatch.compile rotation)
    (ActualCountingSATBatch.compile_polytime rotation hr) f ht
    (fun φ hn=>recover_correct_local rotation hc φ hn f)
    (fun φ hn q hq=>hf q (queries_within rotation hc φ hn q hq))

theorem SharpSAT_mem_FBPP (rotation : EncodedCountingGlobalGraph.Input→List Nat)
    (hc : Correct rotation)
    (hr : ComputableInPolyTime rotation EncodedCountingGlobalGraph.inputEncoding (encList encUnary))
    (F : SharedPhysicalQuery.Query×List Bool→Fraction) (p : Polynomial Nat)
    (hF : PhysicalEvaluatorPromise.RandomizedCorrect CountingPhysicalQueryBitPromise.bound p F)
    (ht : ComputableInPolyTime F SeededPhysicalMedian.evaluatorEncoding fractionEncoding) :
    SharpSAT∈ExactCountingClasses.FBPP encCNF :=
  CountingSATComposition.SharpSAT_mem_FBPP (ActualCountingSATBatch.compile rotation)
    (ActualCountingSATBatch.compile_polytime rotation hr) F p ht
    (fun φ hn=>recover_correct_local rotation hc φ hn)
    (fun φ hn q hq=>hF q (queries_within rotation hc φ hn q hq))

#print axioms SharpSAT_polytime
#print axioms SharpSAT_mem_FBPP
end SourceCountingReduction.CountingSATRotationBridge
