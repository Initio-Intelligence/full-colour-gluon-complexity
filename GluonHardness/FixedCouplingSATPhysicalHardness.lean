import GluonHardness.FixedCouplingEvaluatorTransfer
import GluonHardness.PromisedSATPhysicalHardness

/-! Decision consequences for the literal all-color, complex-helicity summed
squared tree amplitude at every fixed nonzero real algebraic coupling. The
promise concerns momentum bits only; precision is unrestricted and unary. -/
noncomputable section
namespace SourceCountingReduction.FixedCouplingSATPhysicalHardness
open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM RationalInterpolationRuntime
open FixedCouplingEvaluatorTransfer

 theorem SAT_mem_P (g : ℝ) (hg : g≠0) (ha : IsAlgebraic ℚ g)
    (f : SharedPhysicalQuery.Query→Fraction)
    (hc : Correct g PromisedSATPhysicalHardness.kinematicBound f)
    (ht : ComputableInPolyTime f SharedPhysicalQueryRuntime.queryEncoding fractionEncoding) : SAT∈P encCNF := by
  obtain ⟨f',hc',ht'⟩ := exists_deterministic_unit g hg ha _ f hc ht
  exact PromisedSATPhysicalHardness.SAT_mem_P f' hc' ht'

 theorem P_eq_NP (g : ℝ) (hg : g≠0) (ha : IsAlgebraic ℚ g)
    (f : SharedPhysicalQuery.Query→Fraction)
    (hc : Correct g PromisedSATPhysicalHardness.kinematicBound f)
    (ht : ComputableInPolyTime f SharedPhysicalQueryRuntime.queryEncoding fractionEncoding)
    {α : Type} (enc : α↪List Bool) : P enc=NP enc :=
  CookLevin.SAT_npComplete.P_eq_NP_of_mem_P (SAT_mem_P g hg ha f hc ht) enc

 theorem SAT_mem_BPP (g : ℝ) (hg : g≠0) (ha : IsAlgebraic ℚ g)
    (F : SharedPhysicalQuery.Query×List Bool→Fraction) (p : Polynomial Nat)
    (hc : RandomizedCorrect g PromisedSATPhysicalHardness.kinematicBound p F)
    (ht : ComputableInPolyTime F SeededPhysicalMedian.evaluatorEncoding fractionEncoding) : SAT∈BPP encCNF := by
  obtain ⟨F',p',hc',ht'⟩ := exists_randomized_unit g hg ha _ p F hc ht
  exact PromisedSATPhysicalHardness.SAT_mem_BPP F' p' hc' ht'

 theorem NP_subset_BPP (g : ℝ) (hg : g≠0) (ha : IsAlgebraic ℚ g)
    (F : SharedPhysicalQuery.Query×List Bool→Fraction) (p : Polynomial Nat)
    (hc : RandomizedCorrect g PromisedSATPhysicalHardness.kinematicBound p F)
    (ht : ComputableInPolyTime F SeededPhysicalMedian.evaluatorEncoding fractionEncoding)
    {α : Type} (enc : α↪List Bool) : NP enc⊆BPP enc := by
  intro A hA
  exact (CookLevin.SAT_npComplete.2 enc A hA).mem_BPP (SAT_mem_BPP g hg ha F p hc ht)

 theorem no_deterministic_evaluator (g : ℝ) (hg : g≠0) (ha : IsAlgebraic ℚ g)
    {α : Type} (enc : α↪List Bool) (hne : P enc≠NP enc) :
    ¬∃f : SharedPhysicalQuery.Query→Fraction,
      Correct g PromisedSATPhysicalHardness.kinematicBound f ∧
      ComputableInPolyTime f SharedPhysicalQueryRuntime.queryEncoding fractionEncoding := by
  rintro ⟨f,hc,ht⟩
  exact hne (P_eq_NP g hg ha f hc ht enc)

 theorem no_randomized_evaluator (g : ℝ) (hg : g≠0) (ha : IsAlgebraic ℚ g)
    {α : Type} (enc : α↪List Bool) (hne : ¬NP enc⊆BPP enc) :
    ¬∃(F : SharedPhysicalQuery.Query×List Bool→Fraction) (p : Polynomial Nat),
      RandomizedCorrect g PromisedSATPhysicalHardness.kinematicBound p F ∧
      ComputableInPolyTime F SeededPhysicalMedian.evaluatorEncoding fractionEncoding := by
  rintro ⟨F,p,hc,ht⟩
  exact hne (NP_subset_BPP g hg ha F p hc ht enc)

#print axioms P_eq_NP
#print axioms NP_subset_BPP
end SourceCountingReduction.FixedCouplingSATPhysicalHardness
