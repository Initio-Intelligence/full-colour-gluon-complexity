import GluonHardness.EncodedCountingGlobalGraphBatch

/-! Exact batch semantics from one source incidence table and a correct family
of actual rotation tables. These topology obligations remain explicit. -/
namespace EncodedCountingGlobalGraphBatch
open SourceCountingReduction CountingGlobalGraphCore VariableSubdivision Color.MedialNetwork
open RationalInterpolationRuntime
set_option maxHeartbeats 500000

theorem sample_eq (ι : (Fin M × Fin 2) ≃ (Fin N × Fin 3)) (k i : Nat)
    (incidence : List (Nat×Nat))
    (ht : ∀d : Fin M × Fin 2,incidence.getD (finProdFinEquiv d).val (0,0)=((ι d).1.val,(ι d).2.val))
    (rotation : EncodedCountingGlobalGraph.Input → List Nat)
    (R : GraphRibbon (graph ι (i+1) (by omega)))
    (hl : (rotation (((N,M),incidence),i+1)).length=edgeCount N M (i+1)*2)
    (hrot : ∀d : Dart (edgeCount N M (i+1)),
      (rotation (((N,M),incidence),i+1)).getD (finProdFinEquiv d).val 0=
        (finProdFinEquiv (R.rotation d)).val) :
    sample rotation (((N,M),incidence),k) i=
      ActualCoalitionEvaluatorSemantics.data (graph ι (i+1) (by omega)) (classes (i+1)) R :=
  EncodedCountingGlobalGraphRibbon.compile_eq ι (i+1) (by omega)
    (rotation (((N,M),incidence),i+1)) incidence ht R hl hrot

theorem datas_actual (ι : (Fin M × Fin 2) ≃ (Fin N × Fin 3)) (k : Nat)
    (incidence : List (Nat×Nat))
    (ht : ∀d : Fin M × Fin 2,incidence.getD (finProdFinEquiv d).val (0,0)=((ι d).1.val,(ι d).2.val))
    (rotation : EncodedCountingGlobalGraph.Input → List Nat)
    (R : ∀i : Fin (2*M+1),GraphRibbon (graph ι (i.val+1) (by omega)))
    (hl : ∀i : Fin (2*M+1),(rotation (((N,M),incidence),i.val+1)).length=edgeCount N M (i.val+1)*2)
    (hrot : ∀i : Fin (2*M+1),∀d : Dart (edgeCount N M (i.val+1)),
      (rotation (((N,M),incidence),i.val+1)).getD (finProdFinEquiv d).val 0=
        (finProdFinEquiv ((R i).rotation d)).val)
    (i : Fin (2*M+1)) :
    (datas rotation (((N,M),incidence),k)).getD i.val ActualCountingSampleBatch.emptyData=
      ActualCoalitionEvaluatorSemantics.data (graph ι (i.val+1) (by omega)) (classes (i.val+1)) (R i) := by
  rw [datas_lookup rotation (((N,M),incidence),k) i]
  exact sample_eq ι k i.val incidence ht rotation (R i) (hl i) (hrot i)

theorem recover_correct_local (ι : (Fin M × Fin 2) ≃ (Fin N × Fin 3)) (k : Nat)
    (incidence : List (Nat×Nat))
    (ht : ∀d : Fin M × Fin 2,incidence.getD (finProdFinEquiv d).val (0,0)=((ι d).1.val,(ι d).2.val))
    (rotation : EncodedCountingGlobalGraph.Input → List Nat)
    (R : ∀i : Fin (2*M+1),GraphRibbon (graph ι (i.val+1) (by omega)))
    (he : ∀i : Fin (2*M+1),0<edgeCount N M (i.val+1))
    (hl : ∀i : Fin (2*M+1),(rotation (((N,M),incidence),i.val+1)).length=edgeCount N M (i.val+1)*2)
    (hrot : ∀i : Fin (2*M+1),∀d : Dart (edgeCount N M (i.val+1)),
      (rotation (((N,M),incidence),i.val+1)).getD (finProdFinEquiv d).val 0=
        (finProdFinEquiv ((R i).rotation d)).val)
    (f : SharedPhysicalQuery.Query → Fraction)
    (hf : ∀q∈ActualCountingSampleBatch.queries (compile rotation (((N,M),incidence),k)),
      PhysicalAccuracyExtension.Accurate q (f q)) :
    ActualCountingSampleBatch.recover f (compile rotation (((N,M),incidence),k))=
      CountingWheelPartition.independentCount ι k :=
  ActualCountingSampleBatch.recover_correct_local ι k R he _
    (datas_actual ι k incidence ht rotation R hl hrot) f hf

end EncodedCountingGlobalGraphBatch
