import GluonHardness.PromisedCountingPhysicalHardness
import GluonHardness.FixedCouplingEvaluatorTransfer

/-! Exact counting hardness for every fixed nonzero real algebraic coupling.
The physical contract uses the literal coupling-weighted tree norm, arbitrary
requested accuracy and the same fixed polynomial kinematic-bit promise. -/
noncomputable section
namespace SourceCountingReduction.FixedCouplingCountingPhysicalHardness
open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM RationalInterpolationRuntime
open FixedCouplingEvaluatorTransfer
open PromisedCountingPhysicalHardness (kinematicBound)

theorem SharpSAT_polytime (g : ℝ) (hg : g≠0) (ha : IsAlgebraic ℚ g)
    (f : SharedPhysicalQuery.Query→Fraction) (hc : Correct g kinematicBound f)
    (ht : ComputableInPolyTime f SharedPhysicalQueryRuntime.queryEncoding fractionEncoding) :
    ComputableInPolyTime SharpSAT encCNF encNat := by
  obtain ⟨f',hc',ht'⟩ := exists_deterministic_unit g hg ha kinematicBound f hc ht
  exact PromisedCountingPhysicalHardness.SharpSAT_polytime f' hc' ht'

theorem SharpP_subset_FP (g : ℝ) (hg : g≠0) (ha : IsAlgebraic ℚ g)
    (f : SharedPhysicalQuery.Query→Fraction) (hc : Correct g kinematicBound f)
    (ht : ComputableInPolyTime f SharedPhysicalQueryRuntime.queryEncoding fractionEncoding)
    {α : Type} (enc : α↪List Bool) : SharpP enc⊆ExactCountingClasses.FP enc :=
  ExactCountingClasses.SharpP_subset_FP_of_SharpSAT (SharpSAT_polytime g hg ha f hc ht) enc

theorem FP_eq_SharpP (g : ℝ) (hg : g≠0) (ha : IsAlgebraic ℚ g)
    (f : SharedPhysicalQuery.Query→Fraction) (hc : Correct g kinematicBound f)
    (ht : ComputableInPolyTime f SharedPhysicalQueryRuntime.queryEncoding fractionEncoding)
    {α : Type} (enc : α↪List Bool) : ExactCountingClasses.FP enc=SharpP enc :=
  ExactCountingClasses.FP_eq_SharpP_of_SharpSAT (SharpSAT_polytime g hg ha f hc ht) enc

theorem SharpSAT_mem_FBPP (g : ℝ) (hg : g≠0) (ha : IsAlgebraic ℚ g)
    (F : SharedPhysicalQuery.Query×List Bool→Fraction) (p : Polynomial Nat)
    (hc : RandomizedCorrect g kinematicBound p F)
    (ht : ComputableInPolyTime F SeededPhysicalMedian.evaluatorEncoding fractionEncoding) :
    SharpSAT∈ExactCountingClasses.FBPP encCNF := by
  obtain ⟨F',p',hc',ht'⟩ := exists_randomized_unit g hg ha kinematicBound p F hc ht
  exact PromisedCountingPhysicalHardness.SharpSAT_mem_FBPP F' p' hc' ht'

theorem SharpP_subset_FBPP (g : ℝ) (hg : g≠0) (ha : IsAlgebraic ℚ g)
    (F : SharedPhysicalQuery.Query×List Bool→Fraction) (p : Polynomial Nat)
    (hc : RandomizedCorrect g kinematicBound p F)
    (ht : ComputableInPolyTime F SeededPhysicalMedian.evaluatorEncoding fractionEncoding)
    {α : Type} (enc : α↪List Bool) : SharpP enc⊆ExactCountingClasses.FBPP enc :=
  ExactCountingClasses.SharpP_subset_FBPP_of_SharpSAT (SharpSAT_mem_FBPP g hg ha F p hc ht) enc

theorem P_eq_NP (g : ℝ) (hg : g≠0) (ha : IsAlgebraic ℚ g)
    (f : SharedPhysicalQuery.Query→Fraction) (hc : Correct g kinematicBound f)
    (ht : ComputableInPolyTime f SharedPhysicalQueryRuntime.queryEncoding fractionEncoding)
    {α : Type} (enc : α↪List Bool) : P enc=NP enc :=
  ExactCountingDecision.P_eq_NP_of_SharpSAT (SharpSAT_polytime g hg ha f hc ht) enc

theorem NP_subset_BPP (g : ℝ) (hg : g≠0) (ha : IsAlgebraic ℚ g)
    (F : SharedPhysicalQuery.Query×List Bool→Fraction) (p : Polynomial Nat)
    (hc : RandomizedCorrect g kinematicBound p F)
    (ht : ComputableInPolyTime F SeededPhysicalMedian.evaluatorEncoding fractionEncoding)
    {α : Type} (enc : α↪List Bool) : NP enc⊆BPP enc :=
  ExactCountingDecision.NP_subset_BPP_of_SharpSAT (SharpSAT_mem_FBPP g hg ha F p hc ht) enc

theorem no_deterministic_evaluator (g : ℝ) (hg : g≠0) (ha : IsAlgebraic ℚ g)
    {α : Type} (enc : α↪List Bool) (hne : P enc≠NP enc) :
    ¬∃f : SharedPhysicalQuery.Query→Fraction,Correct g kinematicBound f ∧
      ComputableInPolyTime f SharedPhysicalQueryRuntime.queryEncoding fractionEncoding := by
  rintro ⟨f,hc,ht⟩
  exact hne (P_eq_NP g hg ha f hc ht enc)

theorem no_randomized_evaluator (g : ℝ) (hg : g≠0) (ha : IsAlgebraic ℚ g)
    {α : Type} (enc : α↪List Bool) (hne : ¬NP enc⊆BPP enc) :
    ¬∃(F : SharedPhysicalQuery.Query×List Bool→Fraction) (p : Polynomial Nat),
      RandomizedCorrect g kinematicBound p F ∧
      ComputableInPolyTime F SeededPhysicalMedian.evaluatorEncoding fractionEncoding := by
  rintro ⟨F,p,hc,ht⟩
  exact hne (NP_subset_BPP g hg ha F p hc ht enc)

theorem no_deterministic_counting_evaluator (g : ℝ) (hg : g≠0) (ha : IsAlgebraic ℚ g)
    {α : Type} (enc : α↪List Bool) (hne : ¬SharpP enc⊆ExactCountingClasses.FP enc) :
    ¬∃f : SharedPhysicalQuery.Query→Fraction,Correct g kinematicBound f ∧
      ComputableInPolyTime f SharedPhysicalQueryRuntime.queryEncoding fractionEncoding := by
  rintro ⟨f,hc,ht⟩
  exact hne (SharpP_subset_FP g hg ha f hc ht enc)

#print axioms SharpP_subset_FP
#print axioms SharpP_subset_FBPP
#print axioms NP_subset_BPP
end SourceCountingReduction.FixedCouplingCountingPhysicalHardness
