import GluonHardness.RandomizedPhysicalEvaluator
import GluonHardness.ActualCoalitionQuerySupport
import Cslib.Foundations.Data.Polynomial.Monotone

/-! Actual polynomial common budgets obtained from the executed nonadaptive
query list. No external bound on query sizes or counts is assumed. -/
namespace SourceCountingReduction.RandomizedCoalitionBudgets
open Turing.MultiTapeTM RationalInterpolationRuntime
open ActualCoalitionQuerySupport RandomizedPhysicalEvaluator
attribute [local irreducible] ActualCoalitionQuerySupport.queries
abbrev inputEncoding := ActualCoalitionEvaluatorRuntime.inputEncoding
abbrev queryListEncoding := encList SharedPhysicalQueryRuntime.queryEncoding

def querySize (x : ActualCoalitionEvaluator.Input) : Nat := (queryListEncoding (queries x)).length

def repeats (x : ActualCoalitionEvaluator.Input) : Nat := 24*((queries x).length+1)

def blockSize (p : Polynomial Nat) (x : ActualCoalitionEvaluator.Input) : Nat := p.eval (querySize x)

def coins (p : Polynomial Nat) (x : ActualCoalitionEvaluator.Input) : Nat := 2*repeats x*blockSize p x

@[fun_prop] theorem querySize_polytime : ComputableInPolyTime querySize inputEncoding encUnary :=
  (ComputableInPolyTime.encoding_length queryListEncoding).comp queries_polytime

@[fun_prop] theorem repeats_polytime : ComputableInPolyTime repeats inputEncoding encUnary := by
  have hq := queries_polytime
  unfold repeats
  fun_prop

@[fun_prop] theorem blockSize_polytime (p : Polynomial Nat) :
    ComputableInPolyTime (blockSize p) inputEncoding encUnary :=
  (ComputableInPolyTime.unary_eval p).comp querySize_polytime

@[fun_prop] theorem coins_polytime (p : Polynomial Nat) :
    ComputableInPolyTime (coins p) inputEncoding encUnary := by
  unfold coins
  fun_prop

theorem query_size_le (x : ActualCoalitionEvaluator.Input) (q : SharedPhysicalQuery.Query)
    (hq : q∈queries x) : (SharedPhysicalQueryRuntime.queryEncoding q).length≤querySize x := by
  unfold querySize queryListEncoding
  rw [length_encList]
  have hh := List.le_sum_of_mem (List.mem_map.mpr ⟨q,hq,rfl⟩ :
    2*(SharedPhysicalQueryRuntime.queryEncoding q).length+1∈
      (queries x).map (fun q=>2*(SharedPhysicalQueryRuntime.queryEncoding q).length+1))
  omega

theorem blockSize_sufficient (p : Polynomial Nat) (x : ActualCoalitionEvaluator.Input)
    (q : SharedPhysicalQuery.Query) (hq : q∈queries x) : coinCount p q≤blockSize p x :=
  p.eval_mono (query_size_le x q hq)

def decide (F : SharedPhysicalQuery.Query × List Bool → Fraction) (p : Polynomial Nat)
    (z : ActualCoalitionEvaluator.Input × List Bool) : Bool :=
  SeededPhysicalMedian.decide (padded F p) ((repeats z.1,blockSize p z.1,z.2),z.1)

theorem decide_polytime (F : SharedPhysicalQuery.Query × List Bool → Fraction) (p : Polynomial Nat)
    (hF : ComputableInPolyTime F SeededPhysicalMedian.evaluatorEncoding fractionEncoding) :
    ComputableInPolyTime (decide F p) (encPair inputEncoding encBits) encBool := by
  have hs := SeededPhysicalMedian.decide_polytime (padded F p) (padded_polytime F p hF)
  unfold decide
  exact hs.comp (by fun_prop)

#print axioms blockSize_sufficient
#print axioms decide_polytime
end SourceCountingReduction.RandomizedCoalitionBudgets
