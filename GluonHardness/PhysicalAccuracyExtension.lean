import GluonHardness.ActualCoalitionQuerySupport
import GluonHardness.ActualCoalitionEvaluatorReduction
import Mathlib.Topology.Instances.Rat
import Mathlib.Tactic.Positivity

/-! A finite set of accurate physical replies can be extended to a correct
oracle for the semantic theorem. The extension is not claimed computable and
is never executed; finite-support congruence transfers its result back. -/
noncomputable section
namespace SourceCountingReduction.PhysicalAccuracyExtension
open RationalInterpolationRuntime ActualPrimalEvaluatorSemantics
open Color Color.FourGluonSeed Color.EncodedPhysicalQuerySemantics Color.RealSliceFiniteQuery

 def Accurate (q : SharedPhysicalQuery.Query) (a : Fraction) : Prop :=
  ∀n : Nat,q.1.2.length=4+n → 0<q.1.1 →
    (∃ E,Admissible (decodedMomenta q n) E) →
    a.2≠0 ∧ ∃ E,Admissible (decodedMomenta q n) E ∧
      |(value a : Real)-TreeInclusiveObservable.squaredNorm (decodedMomenta q n) E 0|≤
        (1/2 : Real)^q.2*TreeInclusiveObservable.squaredNorm (decodedMomenta q n) E 0

 theorem rational_accuracy (μ : Real) (hμ : 0≤μ) (k : Nat) :
    ∃a : Fraction,a.2≠0 ∧ |(value a : Real)-μ|≤(1/2 : Real)^k*μ := by
  by_cases hz : μ=0
  · subst μ
    exact ⟨(0,1),by norm_num [value]⟩
  have hp : 0<(1/2 : Real)^k*μ := mul_pos (by positivity) (lt_of_le_of_ne hμ (Ne.symm hz))
  obtain ⟨r,hrl,hrh⟩ := exists_rat_btwn (show μ-(1/2 : Real)^k*μ<μ+(1/2 : Real)^k*μ by linarith)
  refine ⟨(r.num,(r.den : Int)),by change (r.den : Int)≠0; exact_mod_cast r.den_ne_zero,?_⟩
  have he : value (r.num,(r.den : Int))=r := by simpa [value] using r.num_div_den
  rw [he,abs_le]
  constructor <;> linarith

 theorem exists_accurate (q : SharedPhysicalQuery.Query) : ∃a,Accurate q a := by
  classical
  by_cases h : ∃n : Nat,q.1.2.length=4+n ∧ 0<q.1.1 ∧ ∃E,Admissible (decodedMomenta q n) E
  · obtain ⟨n,hlen,hden,E,hE⟩ := h
    obtain ⟨a,hvalid,ha⟩ := rational_accuracy
      (TreeInclusiveObservable.squaredNorm (decodedMomenta q n) E 0)
      (TreeInclusiveObservable.squaredNorm_nonneg _ _ _) q.2
    refine ⟨a,?_⟩
    intro n' hlen' _ _
    have hn : n'=n := by omega
    subst n'
    exact ⟨hvalid,E,hE,ha⟩
  · refine ⟨(0,1),?_⟩
    intro n hl hd he
    exact (h ⟨n,hl,hd,he⟩).elim

 def reference (q : SharedPhysicalQuery.Query) : Fraction := Classical.choose (exists_accurate q)

 theorem reference_correct : Correct reference := fun q => Classical.choose_spec (exists_accurate q)

 theorem extend (s : List SharedPhysicalQuery.Query) (f : SharedPhysicalQuery.Query → Fraction)
    (hf : ∀q∈s,Accurate q (f q)) :
    ∃h : SharedPhysicalQuery.Query → Fraction,Correct h ∧ ∀q∈s,h q=f q := by
  classical
  refine ⟨fun q => if q∈s then f q else reference q,?_,?_⟩
  · intro q
    by_cases hq : q∈s
    · simpa only [Accurate,ite_eq_left hq] using hf q hq
    · simpa only [ite_eq_right hq] using reference_correct q
  · intro q hq
    simp only [ite_eq_left hq]

#print axioms rational_accuracy
#print axioms exists_accurate
#print axioms reference_correct
#print axioms extend
end SourceCountingReduction.PhysicalAccuracyExtension
