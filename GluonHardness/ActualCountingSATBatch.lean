import GluonHardness.EncodedSATCountingBatchInput
import GluonHardness.EncodedCountingGlobalGraphBatchSemantics
import GluonHardness.CountingPhysicalQueryBitPromise

/-! Actual unrestricted #SAT source followed by every physical counting sample.
Only the global graph rotation producer remains parameterized. -/
namespace SourceCountingReduction.ActualCountingSATBatch
open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM RationalInterpolationRuntime
open CountingGlobalGraphCore VariableSubdivision Color.MedialNetwork
set_option maxHeartbeats 1500000
attribute [local irreducible] EncodedSATCountingBatchInput.compile EncodedCountingGlobalGraphBatch.compile
  SATPlanarCubicSource.fromSAT EncodedSATCountingBatchInput.incidence ActualSATCubicCounting.compile

def compile (rotation : EncodedCountingGlobalGraph.Input→List Nat) (φ : CNF Nat) :
    ActualCountingSampleBatch.Input :=
  EncodedCountingGlobalGraphBatch.compile rotation (EncodedSATCountingBatchInput.compile φ)

theorem compile_polytime (rotation : EncodedCountingGlobalGraph.Input→List Nat)
    (ht : ComputableInPolyTime rotation EncodedCountingGlobalGraph.inputEncoding (encList encUnary)) :
    ComputableInPolyTime (compile rotation) encCNF ActualCountingSampleBatch.inputEncoding :=
  (EncodedCountingGlobalGraphBatch.compile_polytime rotation ht).comp EncodedSATCountingBatchInput.compile_polytime

noncomputable section
variable (φ : CNF Nat)

theorem recover_correct_local (rotation : EncodedCountingGlobalGraph.Input→List Nat)
    (R : ∀i : Fin (2*(SATPlanarCubicSource.fromSAT φ).2.1.length+1),GraphRibbon (graph (EncodedSATCountingBatchInput.incidence φ) (i.val+1) (by omega)))
    (hN : 0<(SATPlanarCubicSource.fromSAT φ).1)
    (hl : ∀i : Fin (2*(SATPlanarCubicSource.fromSAT φ).2.1.length+1),
      (rotation ((EncodedCoalitionInputSemantics.input (EncodedSATCountingBatchInput.incidence φ)),i.val+1)).length=edgeCount (SATPlanarCubicSource.fromSAT φ).1 (SATPlanarCubicSource.fromSAT φ).2.1.length (i.val+1)*2)
    (hrot : ∀i : Fin (2*(SATPlanarCubicSource.fromSAT φ).2.1.length+1),∀d : Dart (edgeCount (SATPlanarCubicSource.fromSAT φ).1 (SATPlanarCubicSource.fromSAT φ).2.1.length (i.val+1)),
      (rotation ((EncodedCoalitionInputSemantics.input (EncodedSATCountingBatchInput.incidence φ)),i.val+1)).getD (finProdFinEquiv d).val 0=
        (finProdFinEquiv ((R i).rotation d)).val)
    (f : SharedPhysicalQuery.Query→Fraction)
    (hf : ∀q∈ActualCountingSampleBatch.queries (compile rotation φ),PhysicalAccuracyExtension.Accurate q (f q)) :
    ActualCountingSampleBatch.recover f (compile rotation φ)=
      CNFOrderedCountingGraph.count (ActualSATCubicCounting.compile φ).1
        (ActualSATCubicCounting.compile φ).2.1 (ActualSATCubicCounting.compile φ).2.2 := by
  rw [←EncodedSATCountingBatchInput.count_eq_graph φ]
  unfold compile at hf ⊢
  rw [EncodedSATCountingBatchInput.compile_eq] at hf ⊢
  apply EncodedCountingGlobalGraphBatch.recover_correct_local (EncodedSATCountingBatchInput.incidence φ) _ _ _ rotation R
    (fun i=>ActualCountingSampleBatch.edgeCount_pos hN (SATPlanarCubicSource.fromSAT φ).2.1.length (i.val+1)) hl hrot f hf
  intro d
  have h := EncodedSATCountingBatchInput.incidence_lookup φ d
  rw [EncodedSATCountingBatchInput.compile_eq] at h
  exact h

theorem queries_within (rotation : EncodedCountingGlobalGraph.Input→List Nat)
    (R : ∀i : Fin (2*(SATPlanarCubicSource.fromSAT φ).2.1.length+1),GraphRibbon (graph (EncodedSATCountingBatchInput.incidence φ) (i.val+1) (by omega)))
    (hN : 0<(SATPlanarCubicSource.fromSAT φ).1)
    (hl : ∀i : Fin (2*(SATPlanarCubicSource.fromSAT φ).2.1.length+1),
      (rotation ((EncodedCoalitionInputSemantics.input (EncodedSATCountingBatchInput.incidence φ)),i.val+1)).length=edgeCount (SATPlanarCubicSource.fromSAT φ).1 (SATPlanarCubicSource.fromSAT φ).2.1.length (i.val+1)*2)
    (hrot : ∀i : Fin (2*(SATPlanarCubicSource.fromSAT φ).2.1.length+1),∀d : Dart (edgeCount (SATPlanarCubicSource.fromSAT φ).1 (SATPlanarCubicSource.fromSAT φ).2.1.length (i.val+1)),
      (rotation ((EncodedCoalitionInputSemantics.input (EncodedSATCountingBatchInput.incidence φ)),i.val+1)).getD (finProdFinEquiv d).val 0=
        (finProdFinEquiv ((R i).rotation d)).val)
    (q : SharedPhysicalQuery.Query) (hq : q∈ActualCountingSampleBatch.queries (compile rotation φ)) :
    PhysicalEvaluatorPromise.Within CountingPhysicalQueryBitPromise.bound q := by
  unfold compile at hq
  rw [EncodedSATCountingBatchInput.compile_eq] at hq
  unfold EncodedCountingGlobalGraphBatch.compile at hq
  apply CountingPhysicalQueryBitPromise.batch_within (EncodedSATCountingBatchInput.incidence φ)
    (SATPlanarCubicSource.fromSAT φ).2.2 R
    (fun i=>ActualCountingSampleBatch.edgeCount_pos hN (SATPlanarCubicSource.fromSAT φ).2.1.length (i.val+1)) _ _ q hq
  apply EncodedCountingGlobalGraphBatch.datas_actual (EncodedSATCountingBatchInput.incidence φ) _ _ _ rotation R hl hrot
  intro d
  have h := EncodedSATCountingBatchInput.incidence_lookup φ d
  rw [EncodedSATCountingBatchInput.compile_eq] at h
  exact h

end
#print axioms recover_correct_local
#print axioms queries_within
end SourceCountingReduction.ActualCountingSATBatch
