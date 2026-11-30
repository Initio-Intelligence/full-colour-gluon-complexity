import GluonHardness.ActualPrimalEvaluatorReduction
import GluonHardness.GraphRibbonPrimal

/-! The same executable physical evaluator recovers the exact color count of
an actual edge-list graph with a certified genus-zero ribbon realization.
This finite semantic bridge makes no source-hardness assertion. -/
namespace SourceCountingReduction.ActualRibbonEvaluator
open RationalInterpolationRuntime Color.MedialChromatic Color.EncodedMedialTableSemantics

theorem coloring_count {v e : Nat} (he : 0<e)
    {g : SubdivisionInterpolation.EdgeList v e} (R : VariableSubdivision.GraphRibbon g)
    (f : SharedPhysicalQuery.Query → Fraction) (hc : ActualPrimalEvaluatorSemantics.Correct f) :
    ActualPrimalEvaluator.recover f ((e,rotationTable R.rotation),v)=
      SubdivisionInterpolation.properColoringCount g := by
  have hv : vertexCount R.rotation=v := by
    have h := Fintype.card_congr (VariableSubdivision.primalVertexEquiv R)
    simpa only [Fintype.card_fin] using h
  have h := ActualPrimalEvaluatorSemantics.coloring_count he R.rotation R.euler f hc
  simpa only [hv,VariableSubdivision.primal_count R] using h

#print axioms coloring_count
end SourceCountingReduction.ActualRibbonEvaluator
