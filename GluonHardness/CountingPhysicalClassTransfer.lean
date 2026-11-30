import GluonHardness.CountingSATRotationBridge
import GluonHardness.FixedCouplingEvaluatorTransfer

/-! Exact counting-class and fixed-algebraic-coupling consequences of the
actual #SAT batch. The executable rotation implementation is an explicit
checked interface here, to be instantiated by the native compiler endpoint. -/
noncomputable section
namespace SourceCountingReduction.CountingPhysicalClassTransfer
open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM RationalInterpolationRuntime
variable (rotation : EncodedCountingGlobalGraph.Input→List Nat)
  (hc : CountingSATRotationBridge.Correct rotation)
  (hr : ComputableInPolyTime rotation EncodedCountingGlobalGraph.inputEncoding (encList encUnary))
include rotation hc hr

theorem SharpP_subset_FP (f : SharedPhysicalQuery.Query→Fraction)
    (hf : PhysicalEvaluatorPromise.Correct CountingPhysicalQueryBitPromise.bound f)
    (ht : ComputableInPolyTime f SharedPhysicalQueryRuntime.queryEncoding fractionEncoding)
    {α : Type} (enc : α↪List Bool) : SharpP enc⊆ExactCountingClasses.FP enc :=
  ExactCountingClasses.SharpP_subset_FP_of_SharpSAT
    (CountingSATRotationBridge.SharpSAT_polytime rotation hc hr f hf ht) enc

theorem SharpP_subset_FBPP (F : SharedPhysicalQuery.Query×List Bool→Fraction) (p : Polynomial Nat)
    (hf : PhysicalEvaluatorPromise.RandomizedCorrect CountingPhysicalQueryBitPromise.bound p F)
    (ht : ComputableInPolyTime F SeededPhysicalMedian.evaluatorEncoding fractionEncoding)
    {α : Type} (enc : α↪List Bool) : SharpP enc⊆ExactCountingClasses.FBPP enc :=
  ExactCountingClasses.SharpP_subset_FBPP_of_SharpSAT
    (CountingSATRotationBridge.SharpSAT_mem_FBPP rotation hc hr F p hf ht) enc

theorem fixed_coupling_SharpSAT_polytime (g : ℝ) (hg : g≠0) (ha : IsAlgebraic ℚ g)
    (f : SharedPhysicalQuery.Query→Fraction)
    (hf : FixedCouplingEvaluatorTransfer.Correct g CountingPhysicalQueryBitPromise.bound f)
    (ht : ComputableInPolyTime f SharedPhysicalQueryRuntime.queryEncoding fractionEncoding) :
    ComputableInPolyTime SharpSAT encCNF encNat := by
  obtain ⟨f',hf',ht'⟩ := FixedCouplingEvaluatorTransfer.exists_deterministic_unit g hg ha
    CountingPhysicalQueryBitPromise.bound f hf ht
  exact CountingSATRotationBridge.SharpSAT_polytime rotation hc hr f' hf' ht'

theorem fixed_coupling_SharpP_subset_FP (g : ℝ) (hg : g≠0) (ha : IsAlgebraic ℚ g)
    (f : SharedPhysicalQuery.Query→Fraction)
    (hf : FixedCouplingEvaluatorTransfer.Correct g CountingPhysicalQueryBitPromise.bound f)
    (ht : ComputableInPolyTime f SharedPhysicalQueryRuntime.queryEncoding fractionEncoding)
    {α : Type} (enc : α↪List Bool) : SharpP enc⊆ExactCountingClasses.FP enc :=
  ExactCountingClasses.SharpP_subset_FP_of_SharpSAT
    (fixed_coupling_SharpSAT_polytime rotation hc hr g hg ha f hf ht) enc

theorem fixed_coupling_SharpSAT_mem_FBPP (g : ℝ) (hg : g≠0) (ha : IsAlgebraic ℚ g)
    (F : SharedPhysicalQuery.Query×List Bool→Fraction) (p : Polynomial Nat)
    (hf : FixedCouplingEvaluatorTransfer.RandomizedCorrect g CountingPhysicalQueryBitPromise.bound p F)
    (ht : ComputableInPolyTime F SeededPhysicalMedian.evaluatorEncoding fractionEncoding) :
    SharpSAT∈ExactCountingClasses.FBPP encCNF := by
  obtain ⟨F',p',hf',ht'⟩ := FixedCouplingEvaluatorTransfer.exists_randomized_unit g hg ha
    CountingPhysicalQueryBitPromise.bound p F hf ht
  exact CountingSATRotationBridge.SharpSAT_mem_FBPP rotation hc hr F' p' hf' ht'

theorem fixed_coupling_SharpP_subset_FBPP (g : ℝ) (hg : g≠0) (ha : IsAlgebraic ℚ g)
    (F : SharedPhysicalQuery.Query×List Bool→Fraction) (p : Polynomial Nat)
    (hf : FixedCouplingEvaluatorTransfer.RandomizedCorrect g CountingPhysicalQueryBitPromise.bound p F)
    (ht : ComputableInPolyTime F SeededPhysicalMedian.evaluatorEncoding fractionEncoding)
    {α : Type} (enc : α↪List Bool) : SharpP enc⊆ExactCountingClasses.FBPP enc :=
  ExactCountingClasses.SharpP_subset_FBPP_of_SharpSAT
    (fixed_coupling_SharpSAT_mem_FBPP rotation hc hr g hg ha F p hf ht) enc

theorem no_fixed_deterministic_evaluator (g : ℝ) (hg : g≠0) (ha : IsAlgebraic ℚ g)
    {α : Type} (enc : α↪List Bool) (hne : ¬SharpP enc⊆ExactCountingClasses.FP enc) :
    ¬∃f : SharedPhysicalQuery.Query→Fraction,
      FixedCouplingEvaluatorTransfer.Correct g CountingPhysicalQueryBitPromise.bound f ∧
      ComputableInPolyTime f SharedPhysicalQueryRuntime.queryEncoding fractionEncoding := by
  rintro ⟨f,hf,ht⟩
  exact hne (fixed_coupling_SharpP_subset_FP rotation hc hr g hg ha f hf ht enc)

theorem no_fixed_randomized_evaluator (g : ℝ) (hg : g≠0) (ha : IsAlgebraic ℚ g)
    {α : Type} (enc : α↪List Bool) (hne : ¬SharpP enc⊆ExactCountingClasses.FBPP enc) :
    ¬∃(F : SharedPhysicalQuery.Query×List Bool→Fraction) (p : Polynomial Nat),
      FixedCouplingEvaluatorTransfer.RandomizedCorrect g CountingPhysicalQueryBitPromise.bound p F ∧
      ComputableInPolyTime F SeededPhysicalMedian.evaluatorEncoding fractionEncoding := by
  rintro ⟨F,p,hf,ht⟩
  exact hne (fixed_coupling_SharpP_subset_FBPP rotation hc hr g hg ha F p hf ht enc)

#print axioms fixed_coupling_SharpP_subset_FP
#print axioms fixed_coupling_SharpP_subset_FBPP
end SourceCountingReduction.CountingPhysicalClassTransfer
