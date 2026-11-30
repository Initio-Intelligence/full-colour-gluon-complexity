import GluonHardness.SATPhysicalQueryAccuracy

/-! Polynomial-bit kinematic promises. Precision is not restricted by the
promise: it remains a separate unary component of the physical query. -/
namespace SourceCountingReduction.PhysicalEvaluatorPromise
open Cslib.Complexity Turing.MultiTapeTM RationalInterpolationRuntime
open PhysicalAccuracyExtension

/-- Binary common denominator followed by the full list of four binary signed
integer coordinates; the denominator is framed by the pair encoding. -/
abbrev kinematicEncoding := encPair encIntBin (encList SharedPhysicalQueryRuntime.vecEncoding)

def kinematicSize (q : SharedPhysicalQuery.Query) : Nat := (kinematicEncoding q.1).length

/-- A fixed polynomial bounds the complete encoded kinematic input by its own
number of external particles. This bounds every coordinate's bit length too. -/
def Within (P : Polynomial Nat) (q : SharedPhysicalQuery.Query) : Prop :=
  kinematicSize q≤P.eval q.1.2.length

theorem kinematicSize_le_query_size (q : SharedPhysicalQuery.Query) :
    kinematicSize q≤(SharedPhysicalQueryRuntime.queryEncoding q).length := by
  simp only [kinematicSize,SharedPhysicalQueryRuntime.queryEncoding,length_encPair]
  omega

noncomputable section

def Correct (P : Polynomial Nat) (f : SharedPhysicalQuery.Query → Fraction) : Prop :=
  ∀q,Within P q → Accurate q (f q)

def RandomizedCorrect (P p : Polynomial Nat)
    (F : SharedPhysicalQuery.Query × List Bool → Fraction) : Prop :=
  ∀q,Within P q → SATPhysicalQueryAccuracy.Good F p q

/-- A promised evaluator still permits every requested precision at a promised
kinematic point: the predicate ignores the precision component. -/
theorem within_precision (P : Polynomial Nat) (q : SharedPhysicalQuery.Query) (k : Nat) :
    Within P (q.1,k) ↔ Within P q := Iff.rfl

end
end SourceCountingReduction.PhysicalEvaluatorPromise
