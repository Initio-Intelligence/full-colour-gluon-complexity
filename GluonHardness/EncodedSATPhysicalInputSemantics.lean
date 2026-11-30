import GluonHardness.EncodedSATPhysicalInputBridge

/-! Supplied source orders are matched to the actual drawing-derived orders;
all subsequent execution agrees with the already constructed base ribbon. -/
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SourceCountingReduction.EncodedSATPhysicalInput
open Cslib.Logic.PL Cslib.Complexity ClauseRibbon SATIncidenceRibbon
open Color.MedialNetwork VariableSubdivision
attribute [local irreducible] SourceCountingReduction.compile ExactOneToOrdinarySAT.compile
  EncodedOrderedCNF.graph

variable (φ : CNF Nat) (source : List Nat) (reversed : List Bool)
  (hlen : reversed.length=(SourceCountingReduction.compile φ).1.length)
  (hr : ∀c : Fin (SourceCountingReduction.compile φ).1.length,
    reversed.getD c.val false=actualClauseReversed φ c)
  (ht : ∀o : Fin (SourceCountingReduction.compile φ).1.length × Fin 3,
    source.getD (finProdFinEquiv o).val 0=(finProdFinEquiv (actualVariableOrder φ o)).val)

include hlen hr ht in
theorem actual_next_eq : next (φ,source,reversed)=actualVariableTable φ :=
  variable_table_eq (sourceLiterals (SourceCountingReduction.compile φ).1)
    (actualClauseReversed φ) (actualVariableOrder φ) source reversed hlen hr ht

include hlen hr ht in
theorem actual_output_lookup : OutputLookup (SourceCountingReduction.compile φ).1 (actualVariableTable φ)
    (baseRotation (φ,source,reversed)) (actualCompilerOutput φ) :=
  sourceCompilerOutput_lookup (SourceCountingReduction.compile φ).1 (actualSource_lengths φ)
    (actualClauseReversed φ) (actualVariableOrder φ)
    (variable_preserves _ (actualSource_lengths φ) (drawing_compile φ) (DrawingSATIncidence.compiledRibbon φ))
    (fun o p=>(variable_sameCycle _ (actualSource_lengths φ) (drawing_compile φ) (DrawingSATIncidence.compiledRibbon φ) o p).mpr)
    (source_order_euler _ (actualSource_lengths φ) (drawing_compile φ) (DrawingSATIncidence.compiledRibbon φ))
    source reversed hlen hr ht

include hlen hr ht in
theorem actual_base_lookup
    (d : Dart (EncodedOrderedCNF.compile (ExactOneToOrdinarySAT.fromSAT φ,actualVariableTable φ)).2.1.length) :
    (baseRotation (φ,source,reversed)).getD (finProdFinEquiv d).val 0=
      (finProdFinEquiv ((SATPlanarCubicSource.baseRibbon φ).rotation d)).val := by
  have hh := actual_output_lookup φ source reversed hlen hr ht d
  simpa only [SATPlanarCubicSource.baseRibbon,literalRibbon_rotation,ExactOneToOrdinarySAT.fromSAT,EncodedOrderedCNF.compile] using hh

include hlen hr ht in
theorem decide_correct (f : SharedPhysicalQuery.Query → RationalInterpolationRuntime.Fraction)
    (hf : ActualPrimalEvaluatorSemantics.Correct f) :
    decide f (φ,source,reversed)=true ↔ φ.Satisfiable := by
  change EncodedCNFPhysicalInput.decide f
    ((ExactOneToOrdinarySAT.fromSAT φ,next (φ,source,reversed)),baseRotation (φ,source,reversed))=true ↔ _
  rw [actual_next_eq φ source reversed hlen hr ht]
  exact (EncodedCNFPhysicalInput.decide_correct (SATPlanarCubicSource.certificate φ)
    (SATPlanarCubicSource.clause_size φ) (SATPlanarCubicSource.baseRibbon φ)
    (baseRotation (φ,source,reversed)) (actual_base_lookup φ source reversed hlen hr ht) f hf).trans
    (ExactOneToOrdinarySAT.fromSAT_satisfiable φ)

#print axioms actual_next_eq
#print axioms actual_output_lookup
#print axioms actual_base_lookup
#print axioms decide_correct
end SourceCountingReduction.EncodedSATPhysicalInput
