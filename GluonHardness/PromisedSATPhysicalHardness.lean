import GluonHardness.PhysicalQueryBitPromiseSAT
import GluonHardness.PhysicalEvaluatorPromise

/-! Final decision-hardness consequences under the original polynomial-bit
kinematic promise. The fixed polynomial depends only on the proved compiler;
no SAT instance, graph certificate, or precision is part of that promise. -/
noncomputable section
namespace SourceCountingReduction.PromisedSATPhysicalHardness
open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM RationalInterpolationRuntime
open PhysicalEvaluatorPromise

/-- One fixed polynomial in external-particle count bounds the binary kinematic
input of every query used by the reduction. It is a specification constant,
never an additional evaluator input or an executed choice. -/
def kinematicBound : Polynomial Nat := Classical.choose PhysicalQueryBitPromise.sat_polynomial_bound

theorem queries_within (φ : CNF Nat) (hn : (RandomizedSATPhysicalHardness.base φ).1.1≠0)
    (q : SharedPhysicalQuery.Query) (hq : q∈ActualCoalitionQuerySupport.queries (ActualSATPhysicalHardness.compile φ)) :
    Within kinematicBound q :=
  (kinematicSize_le_query_size q).trans
    (Classical.choose_spec PhysicalQueryBitPromise.sat_polynomial_bound φ hn q hq)

/-- Accuracy is required only for polynomial-bit kinematics; every precision
request remains allowed. The executed SAT program has native polynomial time. -/
theorem SAT_mem_P (f : SharedPhysicalQuery.Query → Fraction)
    (hcorrect : Correct kinematicBound f)
    (htime : ComputableInPolyTime f SharedPhysicalQueryRuntime.queryEncoding fractionEncoding) : SAT∈P encCNF :=
  SATPhysicalQueryAccuracy.SAT_mem_P f (fun φ hn q hq=>hcorrect q (queries_within φ hn q hq)) htime

theorem P_eq_NP (f : SharedPhysicalQuery.Query → Fraction)
    (hcorrect : Correct kinematicBound f)
    (htime : ComputableInPolyTime f SharedPhysicalQueryRuntime.queryEncoding fractionEncoding)
    {α : Type} (enc : α ↪ List Bool) : P enc=NP enc :=
  CookLevin.SAT_npComplete.P_eq_NP_of_mem_P (SAT_mem_P f hcorrect htime) enc

/-- Independent fair-bit repetitions, a finite query union bound and exact
padding provide a native BPP algorithm from the promised randomized evaluator. -/
theorem SAT_mem_BPP (F : SharedPhysicalQuery.Query × List Bool → Fraction) (p : Polynomial Nat)
    (hcorrect : RandomizedCorrect kinematicBound p F)
    (htime : ComputableInPolyTime F SeededPhysicalMedian.evaluatorEncoding fractionEncoding) : SAT∈BPP encCNF :=
  SATPhysicalQueryAccuracy.SAT_mem_BPP F p
    (fun φ hn q hq=>hcorrect q (queries_within φ hn q hq)) htime

theorem NP_subset_BPP (F : SharedPhysicalQuery.Query × List Bool → Fraction) (p : Polynomial Nat)
    (hcorrect : RandomizedCorrect kinematicBound p F)
    (htime : ComputableInPolyTime F SeededPhysicalMedian.evaluatorEncoding fractionEncoding)
    {α : Type} (enc : α ↪ List Bool) : NP enc⊆BPP enc := by
  intro A hA
  exact (CookLevin.SAT_npComplete.2 enc A hA).mem_BPP (SAT_mem_BPP F p hcorrect htime)

theorem no_deterministic_evaluator {α : Type} (enc : α ↪ List Bool) (hne : P enc≠NP enc) :
    ¬∃f : SharedPhysicalQuery.Query → Fraction,Correct kinematicBound f ∧
      ComputableInPolyTime f SharedPhysicalQueryRuntime.queryEncoding fractionEncoding := by
  rintro ⟨f,hc,ht⟩
  exact hne (P_eq_NP f hc ht enc)

theorem no_randomized_evaluator {α : Type} (enc : α ↪ List Bool) (hne : ¬NP enc⊆BPP enc) :
    ¬∃(F : SharedPhysicalQuery.Query × List Bool → Fraction) (p : Polynomial Nat),
      RandomizedCorrect kinematicBound p F ∧
      ComputableInPolyTime F SeededPhysicalMedian.evaluatorEncoding fractionEncoding := by
  rintro ⟨F,p,hc,ht⟩
  exact hne (NP_subset_BPP F p hc ht enc)

#print axioms P_eq_NP
#print axioms NP_subset_BPP
#print axioms no_deterministic_evaluator
#print axioms no_randomized_evaluator
end SourceCountingReduction.PromisedSATPhysicalHardness
