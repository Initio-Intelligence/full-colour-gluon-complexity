import GluonHardness.ActualClassedScoreEvaluator
import GluonHardness.RandomizedPhysicalEvaluator
import Cslib.Foundations.Data.Polynomial.Monotone

/-! Executed median-based exact score counter. All repetition and fair-bit
budgets are computed from the literal finite query list. The full encoded list
length is a polynomial upper bound on every individual query length. -/
namespace SourceCountingReduction.RandomizedClassedScoreEvaluator
open Turing.MultiTapeTM RationalInterpolationRuntime RandomizedPhysicalEvaluator
open ActualClassedScoreEvaluator (Input queries)
set_option maxHeartbeats 1000000
attribute [local irreducible] ActualClassedScoreEvaluator.queries ActualClassedScoreEvaluator.count
attribute [local irreducible] SeededPhysicalMedian.evaluate RandomizedPhysicalEvaluator.padded
abbrev inputEncoding := ActualClassedScoreEvaluator.inputEncoding
abbrev queryListEncoding := encList SharedPhysicalQueryRuntime.queryEncoding

def querySize (x : Input) : Nat := (queryListEncoding (queries x)).length
def repeats (x : Input) : Nat := 24*((queries x).length+1)
def blockSize (p : Polynomial Nat) (x : Input) : Nat := p.eval (querySize x)
def coins (p : Polynomial Nat) (x : Input) : Nat := 2*repeats x*blockSize p x

@[fun_prop] theorem querySize_polytime : ComputableInPolyTime querySize inputEncoding encUnary :=
  (ComputableInPolyTime.encoding_length queryListEncoding).comp ActualClassedScoreEvaluator.queries_polytime

@[fun_prop] theorem repeats_polytime : ComputableInPolyTime repeats inputEncoding encUnary := by
  have hq := ActualClassedScoreEvaluator.queries_polytime
  unfold repeats
  fun_prop

@[fun_prop] theorem blockSize_polytime (p : Polynomial Nat) :
    ComputableInPolyTime (blockSize p) inputEncoding encUnary :=
  (ComputableInPolyTime.unary_eval p).comp querySize_polytime

@[fun_prop] theorem coins_polytime (p : Polynomial Nat) :
    ComputableInPolyTime (coins p) inputEncoding encUnary := by
  unfold coins
  fun_prop

theorem query_size_le (x : Input) (q : SharedPhysicalQuery.Query) (hq : q∈queries x) :
    (SharedPhysicalQueryRuntime.queryEncoding q).length≤querySize x := by
  unfold querySize queryListEncoding
  rw [length_encList]
  have hh := List.le_sum_of_mem (List.mem_map.mpr ⟨q,hq,rfl⟩ :
    2*(SharedPhysicalQueryRuntime.queryEncoding q).length+1∈
      (queries x).map (fun q=>2*(SharedPhysicalQueryRuntime.queryEncoding q).length+1))
  omega

theorem blockSize_sufficient (p : Polynomial Nat) (x : Input) (q : SharedPhysicalQuery.Query)
    (hq : q∈queries x) : coinCount p q≤blockSize p x := p.eval_mono (query_size_le x q hq)

/-- The returned natural is the exact decoder output, with one median physical
reply per query. All query positions share a tape of independent sample blocks. -/
def count (F : SharedPhysicalQuery.Query×List Bool→Fraction) (p : Polynomial Nat)
    (z : Input×List Bool) : Nat :=
  ActualClassedScoreEvaluator.count
    (fun q=>SeededPhysicalMedian.evaluate (padded F p) ((repeats z.1,blockSize p z.1,z.2),q)) z.1

theorem count_polytime (F : SharedPhysicalQuery.Query×List Bool→Fraction) (p : Polynomial Nat)
    (hF : ComputableInPolyTime F SeededPhysicalMedian.evaluatorEncoding fractionEncoding) :
    ComputableInPolyTime (count F p) (encPair inputEncoding encBits) encNat := by
  have hs := ActualClassedScoreEvaluator.count_parameterized_polytime SeededPhysicalMedian.parametersEncoding
    (SeededPhysicalMedian.evaluate (padded F p))
    (SeededPhysicalMedian.evaluate_polytime (padded F p) (padded_polytime F p hF))
  have harg : ComputableInPolyTime (fun z : Input×List Bool=>
      ((repeats z.1,blockSize p z.1,z.2),z.1)) (encPair inputEncoding encBits)
      (encPair SeededPhysicalMedian.parametersEncoding inputEncoding) := by fun_prop
  exact hs.comp harg

#print axioms coins_polytime
#print axioms count_polytime
end SourceCountingReduction.RandomizedClassedScoreEvaluator
