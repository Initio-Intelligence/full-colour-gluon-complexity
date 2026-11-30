import GluonHardness.PhysicalMedianBatch
import Complexity.Computability.Complexity.Classes.BPP
import Complexity.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString

/-! A randomized physical evaluator reads a polynomial number of fair bits on
each query. Padding restricts a common random block to that query's own budget;
its marginal success probability is preserved exactly. -/
namespace SourceCountingReduction.RandomizedPhysicalEvaluator
open Cslib.Complexity Turing.MultiTapeTM RationalInterpolationRuntime PhysicalAccuracyExtension
open Finset

def coinCount (p : Polynomial Nat) (q : SharedPhysicalQuery.Query) : Nat :=
  p.eval (SharedPhysicalQueryRuntime.queryEncoding q).length

def padded (F : SharedPhysicalQuery.Query × List Bool → Fraction) (p : Polynomial Nat)
    (z : SharedPhysicalQuery.Query × List Bool) : Fraction :=
  F (z.1,z.2.take (coinCount p z.1))

@[fun_prop] theorem coinCount_polytime (p : Polynomial Nat) : ComputableInPolyTime (coinCount p)
    SharedPhysicalQueryRuntime.queryEncoding encUnary :=
  (ComputableInPolyTime.unary_eval p).comp (ComputableInPolyTime.encoding_length _)

theorem padded_polytime (F : SharedPhysicalQuery.Query × List Bool → Fraction) (p : Polynomial Nat)
    (hF : ComputableInPolyTime F SeededPhysicalMedian.evaluatorEncoding fractionEncoding) :
    ComputableInPolyTime (padded F p) SeededPhysicalMedian.evaluatorEncoding fractionEncoding := by
  have hc := (coinCount_polytime p).comp
    (ComputableInPolyTime.fst SharedPhysicalQueryRuntime.queryEncoding encBits)
  unfold padded
  fun_prop

noncomputable section
attribute [local instance] Classical.propDecidable

def Correct (F : SharedPhysicalQuery.Query × List Bool → Fraction) (p : Polynomial Nat) : Prop :=
  ∀q,2*2^(coinCount p q)≤3*(univ.filter (fun tape : Fin (coinCount p q) → Bool=>
    Accurate q (F (q,List.ofFn tape)))).card

theorem padded_good (F : SharedPhysicalQuery.Query × List Bool → Fraction) (p : Polynomial Nat)
    (hF : Correct F p) (q : SharedPhysicalQuery.Query) (B : Nat) (hB : coinCount p q≤B) :
    2*2^B≤3*(univ.filter (fun tape : Fin B → Bool=>Accurate q (padded F p (q,List.ofFn tape)))).card :=
  SeededMedianTapeSemantics.padded_good hB (fun bits=>Accurate q (F (q,bits))) (hF q)

#print axioms padded_polytime
#print axioms padded_good
end
end SourceCountingReduction.RandomizedPhysicalEvaluator
