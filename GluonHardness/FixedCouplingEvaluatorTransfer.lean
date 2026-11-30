import GluonHardness.FixedCouplingPhysicalEvaluator

/-! Promise-preserving deterministic and fair-bit randomized transfers from any
fixed nonzero real algebraic coupling to the unit-coupling evaluator contract. -/
namespace SourceCountingReduction.FixedCouplingEvaluatorTransfer
open Turing.MultiTapeTM RationalInterpolationRuntime PhysicalEvaluatorPromise
open FixedCouplingPhysicalEvaluator FixedCouplingBisection Finset
set_option maxHeartbeats 1000000

noncomputable def Correct (g : ℝ) (P : Polynomial Nat) (f : SharedPhysicalQuery.Query→Fraction) : Prop :=
  ∀q,Within P q → FixedCouplingPhysicalEvaluator.Accurate g q (f q)

noncomputable def RandomizedCorrect (g : ℝ) (P p : Polynomial Nat)
    (F : SharedPhysicalQuery.Query×List Bool→Fraction) : Prop := by
  classical
  exact ∀q,Within P q →
    2*2^(RandomizedPhysicalEvaluator.coinCount p q)≤3*(univ.filter
      (fun tape : Fin (RandomizedPhysicalEvaluator.coinCount p q)→Bool=>
        FixedCouplingPhysicalEvaluator.Accurate g q (F (q,List.ofFn tape)))).card

def randomizedNormalize (scale : Nat×Nat→Fraction) (F : SharedPhysicalQuery.Query×List Bool→Fraction)
    (z : SharedPhysicalQuery.Query×List Bool) : Fraction :=
  normalizeReply scale z.1 (F (raise z.1,z.2))

noncomputable def raisedBudget (p : Polynomial Nat) : Polynomial Nat := p.comp (Polynomial.X+Polynomial.C 2)

theorem raised_size (q : SharedPhysicalQuery.Query) :
    (SharedPhysicalQueryRuntime.queryEncoding (raise q)).length=
      (SharedPhysicalQueryRuntime.queryEncoding q).length+2 := by
  simp only [SharedPhysicalQueryRuntime.queryEncoding,raise,length_encPair,encUnary_apply,List.length_replicate]
  omega

theorem raised_coins (p : Polynomial Nat) (q : SharedPhysicalQuery.Query) :
    RandomizedPhysicalEvaluator.coinCount (raisedBudget p) q=
      RandomizedPhysicalEvaluator.coinCount p (raise q) := by
  simp only [RandomizedPhysicalEvaluator.coinCount,raisedBudget,Polynomial.eval_comp,
    Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C,raised_size]

attribute [local irreducible] FixedCouplingPolynomial.multiply

theorem randomizedNormalize_polytime (scale : Nat×Nat→Fraction)
    (hs : ComputableInPolyTime scale (encPair encUnary encUnary) fractionEncoding)
    (F : SharedPhysicalQuery.Query×List Bool→Fraction)
    (hF : ComputableInPolyTime F SeededPhysicalMedian.evaluatorEncoding fractionEncoding) :
    ComputableInPolyTime (randomizedNormalize scale F) SeededPhysicalMedian.evaluatorEncoding fractionEncoding := by
  have harg : ComputableInPolyTime (fun z : SharedPhysicalQuery.Query×List Bool=>
      (z.1.1.2.length-2,z.1.2+2)) SeededPhysicalMedian.evaluatorEncoding (encPair encUnary encUnary) := by fun_prop
  have hraise : ComputableInPolyTime (fun z : SharedPhysicalQuery.Query×List Bool=>(raise z.1,z.2))
      SeededPhysicalMedian.evaluatorEncoding SeededPhysicalMedian.evaluatorEncoding := by fun_prop
  exact FixedCouplingPolynomial.multiply_polytime.comp ((hs.comp harg).pair (hF.comp hraise))

noncomputable section
attribute [local instance] Classical.propDecidable

 theorem exists_deterministic_unit (g : ℝ) (hg : g≠0) (ha : IsAlgebraic ℚ g)
    (P : Polynomial Nat) (f : SharedPhysicalQuery.Query→Fraction) (hc : Correct g P f)
    (ht : ComputableInPolyTime f SharedPhysicalQueryRuntime.queryEncoding fractionEncoding) :
    ∃f' : SharedPhysicalQuery.Query→Fraction,PhysicalEvaluatorPromise.Correct P f' ∧
      ComputableInPolyTime f' SharedPhysicalQueryRuntime.queryEncoding fractionEncoding := by
  obtain ⟨scale,hpoly,hden,herror⟩ :=
    FixedAlgebraicCouplingNormalization.exists_inverse_coupling_powers g hg ha
  refine ⟨normalize scale f,?_,normalize_polytime scale hpoly f ht⟩
  intro q hq
  exact normalize_accurate g hg scale hden herror f q (hc (raise q) hq)

 theorem randomizedNormalize_correct (g : ℝ) (hg : g≠0) (scale : Nat×Nat→Fraction)
    (hden : ∀e k,0<(scale (e,k)).2)
    (hscale : ∀e k,|lower (scale (e,k))-(g^(2*e))⁻¹|≤(1/2 : ℝ)^k*(g^(2*e))⁻¹)
    (P p : Polynomial Nat) (F : SharedPhysicalQuery.Query×List Bool→Fraction)
    (hc : RandomizedCorrect g P p F) :
    PhysicalEvaluatorPromise.RandomizedCorrect P (raisedBudget p) (randomizedNormalize scale F) := by
  intro q hq
  have hh := hc (raise q) hq
  rw [←raised_coins p q] at hh
  apply hh.trans
  apply Nat.mul_le_mul_left 3
  apply Finset.card_le_card
  intro tape htape
  simp only [mem_filter,mem_univ,true_and] at htape ⊢
  exact normalizeReply_accurate g hg scale hden hscale q _ htape

 theorem exists_randomized_unit (g : ℝ) (hg : g≠0) (ha : IsAlgebraic ℚ g)
    (P p : Polynomial Nat) (F : SharedPhysicalQuery.Query×List Bool→Fraction)
    (hc : RandomizedCorrect g P p F)
    (ht : ComputableInPolyTime F SeededPhysicalMedian.evaluatorEncoding fractionEncoding) :
    ∃(F' : SharedPhysicalQuery.Query×List Bool→Fraction) (p' : Polynomial Nat),
      PhysicalEvaluatorPromise.RandomizedCorrect P p' F' ∧
      ComputableInPolyTime F' SeededPhysicalMedian.evaluatorEncoding fractionEncoding := by
  obtain ⟨scale,hpoly,hden,herror⟩ :=
    FixedAlgebraicCouplingNormalization.exists_inverse_coupling_powers g hg ha
  exact ⟨randomizedNormalize scale F,raisedBudget p,
    randomizedNormalize_correct g hg scale hden herror P p F hc,
    randomizedNormalize_polytime scale hpoly F ht⟩

#print axioms exists_deterministic_unit
#print axioms exists_randomized_unit
end
end SourceCountingReduction.FixedCouplingEvaluatorTransfer
