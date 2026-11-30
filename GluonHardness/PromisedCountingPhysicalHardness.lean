import GluonHardness.EncodedCountingGlobalRotationCorrect
import GluonHardness.EncodedCountingGlobalRotationRuntime
import GluonHardness.CountingSATRotationBridge
import GluonHardness.ExactCountingDecision

/-! Concrete exact-counting consequences for the full physical observable.
All source orders, graph data, planar ribbons and native rotation tables are
computed and proved internally. Only physical evaluation accuracy and native
polynomial runtime are hypotheses of the public complexity consequences. -/
noncomputable section
namespace SourceCountingReduction.PromisedCountingPhysicalHardness
open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM RationalInterpolationRuntime
open PhysicalEvaluatorPromise

def kinematicBound : Polynomial Nat := CountingPhysicalQueryBitPromise.bound

theorem rotation_correct : CountingSATRotationBridge.Correct EncodedCountingGlobalRotation.compile := by
  intro φ r hr
  exact EncodedCountingGlobalRotationCorrect.compile_eq (EncodedSATCountingBatchInput.incidence φ) r hr

theorem SharpSAT_polytime (f : SharedPhysicalQuery.Query→Fraction)
    (hc : Correct kinematicBound f)
    (ht : ComputableInPolyTime f SharedPhysicalQueryRuntime.queryEncoding fractionEncoding) :
    ComputableInPolyTime SharpSAT encCNF encNat :=
  CountingSATRotationBridge.SharpSAT_polytime EncodedCountingGlobalRotation.compile rotation_correct
    EncodedCountingGlobalRotation.compile_polytime f hc ht

theorem SharpP_subset_FP (f : SharedPhysicalQuery.Query→Fraction)
    (hc : Correct kinematicBound f)
    (ht : ComputableInPolyTime f SharedPhysicalQueryRuntime.queryEncoding fractionEncoding)
    {α : Type} (enc : α↪List Bool) : SharpP enc⊆ExactCountingClasses.FP enc :=
  ExactCountingClasses.SharpP_subset_FP_of_SharpSAT (SharpSAT_polytime f hc ht) enc

theorem FP_eq_SharpP (f : SharedPhysicalQuery.Query→Fraction)
    (hc : Correct kinematicBound f)
    (ht : ComputableInPolyTime f SharedPhysicalQueryRuntime.queryEncoding fractionEncoding)
    {α : Type} (enc : α↪List Bool) : ExactCountingClasses.FP enc=SharpP enc :=
  ExactCountingClasses.FP_eq_SharpP_of_SharpSAT (SharpSAT_polytime f hc ht) enc

theorem SharpSAT_mem_FBPP (F : SharedPhysicalQuery.Query×List Bool→Fraction) (p : Polynomial Nat)
    (hc : RandomizedCorrect kinematicBound p F)
    (ht : ComputableInPolyTime F SeededPhysicalMedian.evaluatorEncoding fractionEncoding) :
    SharpSAT∈ExactCountingClasses.FBPP encCNF :=
  CountingSATRotationBridge.SharpSAT_mem_FBPP EncodedCountingGlobalRotation.compile rotation_correct
    EncodedCountingGlobalRotation.compile_polytime F p hc ht

theorem SharpP_subset_FBPP (F : SharedPhysicalQuery.Query×List Bool→Fraction) (p : Polynomial Nat)
    (hc : RandomizedCorrect kinematicBound p F)
    (ht : ComputableInPolyTime F SeededPhysicalMedian.evaluatorEncoding fractionEncoding)
    {α : Type} (enc : α↪List Bool) : SharpP enc⊆ExactCountingClasses.FBPP enc :=
  ExactCountingClasses.SharpP_subset_FBPP_of_SharpSAT (SharpSAT_mem_FBPP F p hc ht) enc

theorem P_eq_NP (f : SharedPhysicalQuery.Query→Fraction)
    (hc : Correct kinematicBound f)
    (ht : ComputableInPolyTime f SharedPhysicalQueryRuntime.queryEncoding fractionEncoding)
    {α : Type} (enc : α↪List Bool) : P enc=NP enc :=
  ExactCountingDecision.P_eq_NP_of_SharpSAT (SharpSAT_polytime f hc ht) enc

theorem NP_subset_BPP (F : SharedPhysicalQuery.Query×List Bool→Fraction) (p : Polynomial Nat)
    (hc : RandomizedCorrect kinematicBound p F)
    (ht : ComputableInPolyTime F SeededPhysicalMedian.evaluatorEncoding fractionEncoding)
    {α : Type} (enc : α↪List Bool) : NP enc⊆BPP enc :=
  ExactCountingDecision.NP_subset_BPP_of_SharpSAT (SharpSAT_mem_FBPP F p hc ht) enc

theorem no_deterministic_evaluator {α : Type} (enc : α↪List Bool) (hne : P enc≠NP enc) :
    ¬∃f : SharedPhysicalQuery.Query→Fraction,Correct kinematicBound f ∧
      ComputableInPolyTime f SharedPhysicalQueryRuntime.queryEncoding fractionEncoding := by
  rintro ⟨f,hc,ht⟩
  exact hne (P_eq_NP f hc ht enc)

theorem no_randomized_evaluator {α : Type} (enc : α↪List Bool) (hne : ¬NP enc⊆BPP enc) :
    ¬∃(F : SharedPhysicalQuery.Query×List Bool→Fraction) (p : Polynomial Nat),
      RandomizedCorrect kinematicBound p F ∧
      ComputableInPolyTime F SeededPhysicalMedian.evaluatorEncoding fractionEncoding := by
  rintro ⟨F,p,hc,ht⟩
  exact hne (NP_subset_BPP F p hc ht enc)

theorem no_deterministic_counting_evaluator {α : Type} (enc : α↪List Bool)
    (hne : ¬SharpP enc⊆ExactCountingClasses.FP enc) :
    ¬∃f : SharedPhysicalQuery.Query→Fraction,Correct kinematicBound f ∧
      ComputableInPolyTime f SharedPhysicalQueryRuntime.queryEncoding fractionEncoding := by
  rintro ⟨f,hc,ht⟩
  exact hne (SharpP_subset_FP f hc ht enc)

#print axioms SharpP_subset_FP
#print axioms SharpP_subset_FBPP
#print axioms NP_subset_BPP
end SourceCountingReduction.PromisedCountingPhysicalHardness
