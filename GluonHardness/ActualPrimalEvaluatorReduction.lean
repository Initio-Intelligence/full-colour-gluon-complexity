import GluonHardness.ActualPrimalEvaluatorRuntime
import GluonHardness.ActualPrimalEvaluatorSemantics

/-! Deterministic physical evaluator implies a literal polynomial-time exact
coloring evaluator on the represented positive-edge Euler-zero primal domain.
A hardness theorem for a complete encoded source problem is not asserted here. -/
namespace SourceCountingReduction.ActualPrimalEvaluatorReduction
open Turing.MultiTapeTM RationalInterpolationRuntime ActualPrimalEvaluator
open Color Color.MedialNetwork Color.MedialChromatic Color.EncodedMedialTableSemantics

theorem deterministic_reduction (f : SharedPhysicalQuery.Query → Fraction)
    (hf : ComputableInPolyTime f SharedPhysicalQueryRuntime.queryEncoding fractionEncoding)
    (hc : ActualPrimalEvaluatorSemantics.Correct f) :
    ComputableInPolyTime (recover f) ActualPrimalEvaluatorRuntime.inputEncoding encIntBin ∧
    ∀ (m : Nat) (_hm : 0<m) (σ : Equiv.Perm (Dart m)),
      (RibbonEuler.vertexCycleCount σ : Int)-m+
        boundaryCycleCount σ (RibbonEuler.selected Finset.univ)=2*RibbonEuler.componentCount σ Finset.univ →
      recover f ((m,rotationTable σ),vertexCount σ)=
        SubdivisionInterpolation.properColoringCount (primalGraph σ) := by
  refine ⟨ActualPrimalEvaluatorRuntime.recover_polytime f hf,?_⟩
  intro m hm σ he
  exact ActualPrimalEvaluatorSemantics.coloring_count hm σ he f hc

#print axioms deterministic_reduction
end SourceCountingReduction.ActualPrimalEvaluatorReduction
