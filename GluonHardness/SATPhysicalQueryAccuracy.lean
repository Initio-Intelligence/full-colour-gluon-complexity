import GluonHardness.RandomizedSATPhysicalHardness

/-! The SAT programs need evaluator accuracy only on their executed finite query
support. These lemmas allow an explicit physical-input promise to be imposed
without executing a choice-defined completion of the evaluator. -/
noncomputable section
namespace SourceCountingReduction.SATPhysicalQueryAccuracy
open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM RationalInterpolationRuntime
open PhysicalAccuracyExtension RandomizedSATPhysicalHardness Finset
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
attribute [local irreducible] ActualSATPhysicalHardness.compile ActualSATPhysicalHardness.decide
  ActualCoalitionEvaluator.decide RandomizedSATPhysicalHardness.decide
  RandomizedCoalitionBudgets.decide

def Good (F : SharedPhysicalQuery.Query × List Bool → Fraction) (p : Polynomial Nat)
    (q : SharedPhysicalQuery.Query) : Prop :=
  2*2^(RandomizedPhysicalEvaluator.coinCount p q)≤3*(univ.filter
    (fun tape : Fin (RandomizedPhysicalEvaluator.coinCount p q) → Bool=>
      Accurate q (F (q,List.ofFn tape)))).card

theorem deterministic_eq_answer (f : SharedPhysicalQuery.Query → Fraction) (φ : CNF Nat)
    (hf : (base φ).1.1≠0 → ∀q∈ActualCoalitionQuerySupport.queries (ActualSATPhysicalHardness.compile φ),
      Accurate q (f q)) : ActualSATPhysicalHardness.decide f φ=answer φ := by
  rw [deterministic_eq]
  by_cases hz : (base φ).1.1=0
  · simp only [ite_eq_left hz,answer,deterministic_eq]
  · rw [ite_eq_right hz]
    exact local_spec φ hz f (hf hz)

theorem SAT_mem_P (f : SharedPhysicalQuery.Query → Fraction)
    (hf : ∀φ : CNF Nat,(base φ).1.1≠0 →
      ∀q∈ActualCoalitionQuerySupport.queries (ActualSATPhysicalHardness.compile φ),Accurate q (f q))
    (htime : ComputableInPolyTime f SharedPhysicalQueryRuntime.queryEncoding fractionEncoding) : SAT∈P encCNF := by
  refine ⟨ActualSATPhysicalHardness.decide f,ActualSATPhysicalHardness.decide_polytime f htime,?_⟩
  intro φ
  rw [deterministic_eq_answer f φ (hf φ)]
  exact (answer_correct φ).symm

theorem P_eq_NP (f : SharedPhysicalQuery.Query → Fraction)
    (hf : ∀φ : CNF Nat,(base φ).1.1≠0 →
      ∀q∈ActualCoalitionQuerySupport.queries (ActualSATPhysicalHardness.compile φ),Accurate q (f q))
    (htime : ComputableInPolyTime f SharedPhysicalQueryRuntime.queryEncoding fractionEncoding)
    {α : Type} (enc : α ↪ List Bool) : P enc=NP enc :=
  CookLevin.SAT_npComplete.P_eq_NP_of_mem_P (SAT_mem_P f hf htime) enc

theorem correct_count (F : SharedPhysicalQuery.Query × List Bool → Fraction) (p : Polynomial Nat)
    (φ : CNF Nat) (hf : (base φ).1.1≠0 →
      ∀q∈ActualCoalitionQuerySupport.queries (ActualSATPhysicalHardness.compile φ),Good F p q) :
    2*2^(coins p φ)≤3*(univ.filter (fun tape : Fin (coins p φ) → Bool=>
      decide F p (φ,List.ofFn tape)=answer φ)).card := by
  by_cases hz : (base φ).1.1=0
  · have ha : answer φ=((base φ).1.2.2==0) := by
      simp only [answer,deterministic_eq,ite_eq_left hz]
    simp only [RandomizedSATPhysicalHardness.decide,ite_eq_left hz,ha,filter_true,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
    omega
  · have hh := RandomizedCoalitionCorrect.correct_count_local F p (ActualSATPhysicalHardness.compile φ)
        (answer φ) (hf hz) (local_spec φ hz)
    convert hh using 2
    congr 1
    apply congrArg Finset.card
    ext tape
    simp only [mem_filter,mem_univ,true_and,RandomizedSATPhysicalHardness.decide,ite_eq_right hz]

theorem padded_correct_count (F : SharedPhysicalQuery.Query × List Bool → Fraction) (p : Polynomial Nat)
    (φ : CNF Nat) (hf : (base φ).1.1≠0 →
      ∀q∈ActualCoalitionQuerySupport.queries (ActualSATPhysicalHardness.compile φ),Good F p q)
    (K : Nat) (hK : coins p φ≤K) :
    2*2^K≤3*(univ.filter (fun tape : Fin K → Bool=>padded F p (φ,List.ofFn tape)=answer φ)).card := by
  change 2*2^K≤3*(univ.filter (fun tape : Fin K → Bool=>
    decide F p (φ,(List.ofFn tape).take (coins p φ))=answer φ)).card
  rw [Cslib.BitString.card_filter_take hK (fun bits=>decide F p (φ,bits)=answer φ)]
  have hh := Nat.mul_le_mul_left (2^(K-coins p φ)) (correct_count F p φ hf)
  have he : 2^K=2^(K-coins p φ)*2^(coins p φ) := by rw [←pow_add,Nat.sub_add_cancel hK]
  rw [he]
  nlinarith

theorem SAT_mem_BPP (F : SharedPhysicalQuery.Query × List Bool → Fraction) (p : Polynomial Nat)
    (hf : ∀φ : CNF Nat,(base φ).1.1≠0 →
      ∀q∈ActualCoalitionQuerySupport.queries (ActualSATPhysicalHardness.compile φ),Good F p q)
    (htime : ComputableInPolyTime F SeededPhysicalMedian.evaluatorEncoding fractionEncoding) : SAT∈BPP encCNF := by
  obtain ⟨q,hq⟩ := (coins_polytime p).polyBounded.exists_polynomial
  refine ⟨q,padded F p,padded_polytime F p htime,fun φ=>⟨?_,?_⟩⟩
  · intro hφ
    have ha : answer φ=true := (answer_correct φ).mpr hφ
    simpa only [ha] using padded_correct_count F p φ (hf φ) _ (hq φ)
  · intro hφ
    have ha : answer φ=false := by
      cases h : answer φ
      · rfl
      · exact (hφ ((answer_correct φ).mp h)).elim
    simpa only [ha] using padded_correct_count F p φ (hf φ) _ (hq φ)

theorem NP_subset_BPP (F : SharedPhysicalQuery.Query × List Bool → Fraction) (p : Polynomial Nat)
    (hf : ∀φ : CNF Nat,(base φ).1.1≠0 →
      ∀q∈ActualCoalitionQuerySupport.queries (ActualSATPhysicalHardness.compile φ),Good F p q)
    (htime : ComputableInPolyTime F SeededPhysicalMedian.evaluatorEncoding fractionEncoding)
    {α : Type} (enc : α ↪ List Bool) : NP enc⊆BPP enc := by
  intro A hA
  exact (CookLevin.SAT_npComplete.2 enc A hA).mem_BPP (SAT_mem_BPP F p hf htime)

#print axioms P_eq_NP
#print axioms NP_subset_BPP
end SourceCountingReduction.SATPhysicalQueryAccuracy
