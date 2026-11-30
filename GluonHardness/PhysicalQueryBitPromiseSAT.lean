import GluonHardness.PhysicalQueryBitPromiseSupport
import GluonHardness.RandomizedSATPhysicalHardness

/-! The polynomial bit promise on the exact original-SAT physical query support. -/
noncomputable section
namespace SourceCountingReduction.PhysicalQueryBitPromise
open Turing.MultiTapeTM Cslib.Logic.PL Color.MedialNetwork VariableSubdivision
open CubicRegularizerRibbon ISRegularizerSemantics CNFIndependentIncidence
open EncodedPlanarCubicInput ActualCoalitionQuerySupport
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] EncodedPlanarCubicInput.compile ActualSATPhysicalHardness.compile
  RandomizedSATPhysicalHardness.base ActualSATPhysicalHardness.prepared
  EncodedSATPhysicalInput.baseRotation EncodedSATPhysicalInput.next ExactOneToOrdinarySAT.fromSAT
  EncodedOrderedCNF.graph SourceCountingReduction.compile EncodedActualSourceOrders.compile
  SATIncidenceRibbon.actualVariableTable EncodedPlanarCubicInput.outputIncidence
  EncodedISRegularizer.graph EncodedISRegularizer.deficits CubicRegularizerRibbon.listedGraph

theorem planar_polynomial_bound : ∃P : Polynomial Nat,∀(N : Nat) (es : List EncodedCNFIndependent.Edge)
    (h : Valid N es) (R : GraphRibbon (listedGraph N es h)) (table : List Nat),
    (∀d : Dart es.length,table.getD (finProdFinEquiv d).val 0=(finProdFinEquiv (R.rotation d)).val) →
    (∀v : Fin N,degree es v.val≤3) → 0<N → ∀(K : Nat) (q : SharedPhysicalQuery.Query),
      q∈queries (EncodedPlanarCubicInput.compile ((N,es,K),table)) →
        (SharedPhysicalQueryRuntime.queryEncoding q).length≤P.eval q.1.2.length := by
  obtain ⟨P,hP⟩ := coalition_polynomial_bound
  refine ⟨P,?_⟩
  intro N es h R table ht hd hN K q hq
  rw [compile_eq_input N es h R table ht hd K] at hq
  exact hP _ _ (outputIncidence N es h R table ht hd)
    (output_genus_zero N es h R table ht hd) (by omega) _ q hq

theorem sat_base_eq (φ : CNF Nat) : RandomizedSATPhysicalHardness.base φ=
    (EncodedOrderedCNF.compile (ExactOneToOrdinarySAT.fromSAT φ,SATIncidenceRibbon.actualVariableTable φ),
      EncodedSATPhysicalInput.baseRotation (ActualSATPhysicalHardness.prepared φ)) := by
  have hn : EncodedSATPhysicalInput.next (ActualSATPhysicalHardness.prepared φ)=
      SATIncidenceRibbon.actualVariableTable φ := by
    simpa only [ActualSATPhysicalHardness.prepared] using EncodedSATPhysicalInput.actual_next_eq φ
      (EncodedActualSourceOrders.compile φ).1 (EncodedActualSourceOrders.compile φ).2
      (EncodedActualSourceOrders.reversals_length φ) (EncodedActualSourceOrders.reversals_lookup φ)
      (EncodedActualSourceOrders.variableTable_lookup φ)
  unfold RandomizedSATPhysicalHardness.base EncodedCNFPhysicalInput.base EncodedSATPhysicalInput.prepared
    EncodedSATPhysicalInput.ordinary
  rw [hn]
  simp only [ActualSATPhysicalHardness.prepared]

theorem sat_compile_eq (φ : CNF Nat) : ActualSATPhysicalHardness.compile φ=
    EncodedPlanarCubicInput.compile (RandomizedSATPhysicalHardness.base φ) := by
  unfold ActualSATPhysicalHardness.compile EncodedSATPhysicalInput.compile EncodedCNFPhysicalInput.compile
    RandomizedSATPhysicalHardness.base
  rfl

/-- Every literal query issued on a nonzero original-SAT instance satisfies one
uniform polynomial bound in its own particle count, including serialized
momentum coordinates and unary requested accuracy. -/
theorem sat_polynomial_bound : ∃P : Polynomial Nat,∀(φ : CNF Nat),
    (RandomizedSATPhysicalHardness.base φ).1.1≠0 → ∀q∈queries (ActualSATPhysicalHardness.compile φ),
      (SharedPhysicalQueryRuntime.queryEncoding q).length≤P.eval q.1.2.length := by
  obtain ⟨P,hP⟩ := planar_polynomial_bound
  refine ⟨P,?_⟩
  intro φ hn q hq
  rw [sat_compile_eq,sat_base_eq] at hq
  rw [sat_base_eq] at hn
  exact hP _ _ (CNFOrderedDegree.edge_valid (SATPlanarCubicSource.certificate φ))
    (SATPlanarCubicSource.baseRibbon φ)
    (EncodedSATPhysicalInput.baseRotation (ActualSATPhysicalHardness.prepared φ))
    (by simpa only [ActualSATPhysicalHardness.prepared,EncodedOrderedCNF.compile] using (EncodedSATPhysicalInput.actual_base_lookup φ
      (EncodedActualSourceOrders.compile φ).1 (EncodedActualSourceOrders.compile φ).2
      (EncodedActualSourceOrders.reversals_length φ) (EncodedActualSourceOrders.reversals_lookup φ)
      (EncodedActualSourceOrders.variableTable_lookup φ)))
    (CNFOrderedDegree.degree_le_three (SATPlanarCubicSource.certificate φ) (SATPlanarCubicSource.clause_size φ))
    (by simpa only [EncodedOrderedCNF.compile] using Nat.pos_of_ne_zero hn) _ q hq

#print axioms sat_polynomial_bound
end SourceCountingReduction.PhysicalQueryBitPromise
