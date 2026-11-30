import GluonHardness.ActualPrimalRecovery

/-! The evaluator sees only the integer momentum data and requested precision.
No graph, schedule, polarization basis, or interpolation index is supplied to it. -/
namespace SourceCountingReduction.ActualPrimalEvaluator
open RationalInterpolationRuntime
abbrev Input := EncodedPrimalQueries.Input × Nat

def replies (f : SharedPhysicalQuery.Query → Fraction) (x : EncodedPrimalQueries.Input) :
    ActualPrimalRecovery.Replies :=
  (EncodedPrimalQueries.compile x).map (fun family => family.map (fun row => row.map f))

def recover (f : SharedPhysicalQuery.Query → Fraction) (x : Input) : Int :=
  ActualPrimalRecovery.recover (x,replies f x.1)
end SourceCountingReduction.ActualPrimalEvaluator
