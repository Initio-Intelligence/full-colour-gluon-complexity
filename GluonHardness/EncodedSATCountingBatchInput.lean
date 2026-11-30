import GluonHardness.EncodedCountingGlobalGraphBatch
import GluonHardness.PhysicalQueryBitPromiseSAT
import GluonHardness.CountingIncidenceSource

/-! Unconditional native #SAT-to-counting-source input. This reuses the actual
executed drawing/order/regularizer/incidence compiler. Its minimal-anchor port
numbering is retained, rather than identified with an unrelated choice-based
semantic numbering. The literal cubic graph and counting factor are unchanged. -/
namespace SourceCountingReduction.EncodedSATCountingBatchInput
open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open Color.MedialNetwork VariableSubdivision CoalitionRibbonSplice
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] ActualSATPhysicalHardness.compile ActualSATPhysicalHardness.prepared
  SourceCountingReduction.compile SATIncidenceRibbon.actualVariableTable
  EncodedSATPhysicalInput.baseRotation EncodedSATPhysicalInput.next EncodedActualSourceOrders.compile
  EncodedISRegularizer.graph EncodedISRegularizer.deficits EncodedOrderedCNF.graph

def compile (φ : CNF Nat) : EncodedCountingGlobalGraphBatch.Input := ActualSATPhysicalHardness.compile φ

theorem compile_polytime : ComputableInPolyTime compile encCNF EncodedCountingGlobalGraphBatch.inputEncoding :=
  ActualSATPhysicalHardness.compile_polytime

theorem base_lookup (φ : CNF Nat)
    (d : Dart (EncodedOrderedCNF.compile
      (ExactOneToOrdinarySAT.fromSAT φ,SATIncidenceRibbon.actualVariableTable φ)).2.1.length) :
    (EncodedSATPhysicalInput.baseRotation (ActualSATPhysicalHardness.prepared φ)).getD
      (finProdFinEquiv d).val 0=(finProdFinEquiv ((SATPlanarCubicSource.baseRibbon φ).rotation d)).val := by
  simpa only [ActualSATPhysicalHardness.prepared,EncodedOrderedCNF.compile] using
    EncodedSATPhysicalInput.actual_base_lookup φ (EncodedActualSourceOrders.compile φ).1
      (EncodedActualSourceOrders.compile φ).2 (EncodedActualSourceOrders.reversals_length φ)
      (EncodedActualSourceOrders.reversals_lookup φ) (EncodedActualSourceOrders.variableTable_lookup φ) d

noncomputable def incidence (φ : CNF Nat) : Incidence (SATPlanarCubicSource.fromSAT φ).1
    (SATPlanarCubicSource.fromSAT φ).2.1.length :=
  EncodedPlanarCubicInput.outputIncidence _ _
    (CNFOrderedDegree.edge_valid (SATPlanarCubicSource.certificate φ))
    (SATPlanarCubicSource.baseRibbon φ)
    (EncodedSATPhysicalInput.baseRotation (ActualSATPhysicalHardness.prepared φ)) (base_lookup φ)
    (CNFOrderedDegree.degree_le_three (SATPlanarCubicSource.certificate φ) (SATPlanarCubicSource.clause_size φ))

theorem compile_eq (φ : CNF Nat) :
    compile φ=(EncodedCoalitionInputSemantics.input (incidence φ),(SATPlanarCubicSource.fromSAT φ).2.2) := by
  rw [compile,PhysicalQueryBitPromise.sat_compile_eq,PhysicalQueryBitPromise.sat_base_eq]
  exact EncodedPlanarCubicInput.compile_eq_input _ _
    (CNFOrderedDegree.edge_valid (SATPlanarCubicSource.certificate φ))
    (SATPlanarCubicSource.baseRibbon φ)
    (EncodedSATPhysicalInput.baseRotation (ActualSATPhysicalHardness.prepared φ)) (base_lookup φ)
    (CNFOrderedDegree.degree_le_three (SATPlanarCubicSource.certificate φ) (SATPlanarCubicSource.clause_size φ)) _

theorem genus_zero (φ : CNF Nat) : CoalitionSubdivision.SourceGenusZero (incidence φ) :=
  EncodedPlanarCubicInput.output_genus_zero _ _
    (CNFOrderedDegree.edge_valid (SATPlanarCubicSource.certificate φ))
    (SATPlanarCubicSource.baseRibbon φ)
    (EncodedSATPhysicalInput.baseRotation (ActualSATPhysicalHardness.prepared φ)) (base_lookup φ)
    (CNFOrderedDegree.degree_le_three (SATPlanarCubicSource.certificate φ) (SATPlanarCubicSource.clause_size φ))

theorem incidence_left (φ : CNF Nat) (e : Fin (SATPlanarCubicSource.fromSAT φ).2.1.length) :
    ((incidence φ (e,0)).1).val=((SATPlanarCubicSource.fromSAT φ).2.1.get e).1 :=
  EncodedPlanarCubicInput.output_left _ _
    (CNFOrderedDegree.edge_valid (SATPlanarCubicSource.certificate φ))
    (SATPlanarCubicSource.baseRibbon φ)
    (EncodedSATPhysicalInput.baseRotation (ActualSATPhysicalHardness.prepared φ)) (base_lookup φ)
    (CNFOrderedDegree.degree_le_three (SATPlanarCubicSource.certificate φ) (SATPlanarCubicSource.clause_size φ)) e

theorem incidence_right (φ : CNF Nat) (e : Fin (SATPlanarCubicSource.fromSAT φ).2.1.length) :
    ((incidence φ (e,1)).1).val=((SATPlanarCubicSource.fromSAT φ).2.1.get e).2 :=
  EncodedPlanarCubicInput.output_right _ _
    (CNFOrderedDegree.edge_valid (SATPlanarCubicSource.certificate φ))
    (SATPlanarCubicSource.baseRibbon φ)
    (EncodedSATPhysicalInput.baseRotation (ActualSATPhysicalHardness.prepared φ)) (base_lookup φ)
    (CNFOrderedDegree.degree_le_three (SATPlanarCubicSource.certificate φ) (SATPlanarCubicSource.clause_size φ)) e

theorem dimensions (φ : CNF Nat) :
    (compile φ).1.1=((SATPlanarCubicSource.fromSAT φ).1,(SATPlanarCubicSource.fromSAT φ).2.1.length) := by
  rw [compile_eq]
  rfl

theorem target_eq (φ : CNF Nat) : (compile φ).2=(SATPlanarCubicSource.fromSAT φ).2.2 := by
  rw [compile_eq]

theorem incidence_length (φ : CNF Nat) :
    (compile φ).1.2.length=(SATPlanarCubicSource.fromSAT φ).2.1.length*2 := by
  rw [compile_eq]
  simp only [EncodedCoalitionInputSemantics.input,List.length_ofFn]

theorem incidence_lookup (φ : CNF Nat) (d : Dart (SATPlanarCubicSource.fromSAT φ).2.1.length) :
    (compile φ).1.2.getD (finProdFinEquiv d).val (0,0)=((incidence φ d).1.val,(incidence φ d).2.val) := by
  rw [compile_eq]
  have he : (finProdFinEquiv d).val=2*d.1.val+d.2.val := by
    change d.2.val+2*d.1.val=_
    omega
  rw [he]
  exact EncodedCoalitionInputSemantics.input_get (incidence φ) d

theorem count_eq_graph (φ : CNF Nat) :
    CountingWheelPartition.independentCount (incidence φ) (SATPlanarCubicSource.fromSAT φ).2.2=
      CNFOrderedCountingGraph.count (ActualSATCubicCounting.compile φ).1
        (ActualSATCubicCounting.compile φ).2.1 (ActualSATCubicCounting.compile φ).2.2 := by
  rw [CountingIncidenceSource.count_eq _ _ (incidence_left φ) (incidence_right φ),
    ActualSATCubicCounting.compile_eq]

theorem count_eq (φ : CNF Nat) :
    CountingWheelPartition.independentCount (incidence φ) (SATPlanarCubicSource.fromSAT φ).2.2=
      ActualSATCubicCounting.factor φ*SharpSAT φ := by
  rw [CountingIncidenceSource.count_eq _ _ (incidence_left φ) (incidence_right φ)]
  rw [←ActualSATCubicCounting.compile_eq]
  exact ActualSATCubicCounting.count_eq φ

end SourceCountingReduction.EncodedSATCountingBatchInput
