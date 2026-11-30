import GluonHardness.ActualSATPhysicalHardness
import GluonHardness.RandomizedCoalitionCorrect
import Complexity.Computability.Complexity.Classes.BPP.Reduction

/-! The actual SAT compiler followed by the seeded median physical evaluator.
The original zero-vertex branch is preserved. Randomness is supplied explicitly. -/
namespace SourceCountingReduction.RandomizedSATPhysicalHardness
open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM RationalInterpolationRuntime
open PhysicalAccuracyExtension Finset
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] ActualSATPhysicalHardness.compile ActualSATPhysicalHardness.prepared
  EncodedSATPhysicalInput.prepared EncodedCNFPhysicalInput.base EncodedPlanarCubicInput.compile
  RandomizedCoalitionBudgets.decide RandomizedCoalitionBudgets.coins
  ActualSATPhysicalHardness.decide EncodedSATPhysicalInput.decide EncodedCNFPhysicalInput.decide
  EncodedPlanarCubicInput.decide EncodedSATPhysicalInput.compile EncodedCNFPhysicalInput.compile

def base (φ : CNF Nat) : EncodedPlanarCubicInput.Input :=
  EncodedCNFPhysicalInput.base (EncodedSATPhysicalInput.prepared (ActualSATPhysicalHardness.prepared φ))

@[fun_prop] theorem base_polytime : ComputableInPolyTime base encCNF EncodedPlanarCubicInput.inputEncoding :=
  EncodedCNFPhysicalInput.base_polytime.comp
    (EncodedSATPhysicalInput.prepared_polytime.comp ActualSATPhysicalHardness.prepared_polytime)

def coins (p : Polynomial Nat) (φ : CNF Nat) : Nat :=
  RandomizedCoalitionBudgets.coins p (ActualSATPhysicalHardness.compile φ)

@[fun_prop] theorem coins_polytime (p : Polynomial Nat) : ComputableInPolyTime (coins p) encCNF encUnary :=
  (RandomizedCoalitionBudgets.coins_polytime p).comp ActualSATPhysicalHardness.compile_polytime

def decide (F : SharedPhysicalQuery.Query × List Bool → Fraction) (p : Polynomial Nat)
    (z : CNF Nat × List Bool) : Bool :=
  if (base z.1).1.1=0 then ((base z.1).1.2.2==0)
  else RandomizedCoalitionBudgets.decide F p (ActualSATPhysicalHardness.compile z.1,z.2)

theorem decide_polytime (F : SharedPhysicalQuery.Query × List Bool → Fraction) (p : Polynomial Nat)
    (hF : ComputableInPolyTime F SeededPhysicalMedian.evaluatorEncoding fractionEncoding) :
    ComputableInPolyTime (decide F p) (encPair encCNF encBits) encBool := by
  have hb := base_polytime.comp (ComputableInPolyTime.fst encCNF encBits)
  have hc := ActualSATPhysicalHardness.compile_polytime.comp (ComputableInPolyTime.fst encCNF encBits)
  have hd := (RandomizedCoalitionBudgets.decide_polytime F p hF).comp
    (hc.pair (ComputableInPolyTime.snd encCNF encBits))
  unfold decide
  fun_prop

theorem deterministic_eq (f : SharedPhysicalQuery.Query → Fraction) (φ : CNF Nat) :
    ActualSATPhysicalHardness.decide f φ=
      if (base φ).1.1=0 then ((base φ).1.2.2==0)
      else ActualCoalitionEvaluator.decide f (ActualSATPhysicalHardness.compile φ) := by
  unfold ActualSATPhysicalHardness.decide EncodedSATPhysicalInput.decide EncodedCNFPhysicalInput.decide
    EncodedPlanarCubicInput.decide base ActualSATPhysicalHardness.compile
    EncodedSATPhysicalInput.compile EncodedCNFPhysicalInput.compile
  rfl

noncomputable def answer (φ : CNF Nat) : Bool := ActualSATPhysicalHardness.decide reference φ

theorem answer_correct (φ : CNF Nat) : answer φ=true ↔ φ.Satisfiable :=
  ActualSATPhysicalHardness.decide_correct reference reference_correct φ

theorem local_spec (φ : CNF Nat) (hn : (base φ).1.1≠0)
    (f : SharedPhysicalQuery.Query → Fraction)
    (hf : ∀q∈ActualCoalitionQuerySupport.queries (ActualSATPhysicalHardness.compile φ),Accurate q (f q)) :
    ActualCoalitionEvaluator.decide f (ActualSATPhysicalHardness.compile φ)=answer φ := by
  obtain ⟨g,hg,he⟩ := extend _ f hf
  rw [ActualCoalitionQuerySupport.decide_congr _ f g (fun q hq=>(he q hq).symm)]
  have hd : ActualSATPhysicalHardness.decide g φ=answer φ := by
    apply Bool.eq_iff_iff.mpr
    exact (ActualSATPhysicalHardness.decide_correct g hg φ).trans (answer_correct φ).symm
  simpa only [deterministic_eq,ite_eq_right hn] using hd

noncomputable section
attribute [local instance] Classical.propDecidable

theorem correct_count (F : SharedPhysicalQuery.Query × List Bool → Fraction) (p : Polynomial Nat)
    (hF : RandomizedPhysicalEvaluator.Correct F p) (φ : CNF Nat) :
    2*2^(coins p φ)≤3*(univ.filter (fun tape : Fin (coins p φ) → Bool=>
      decide F p (φ,List.ofFn tape)=answer φ)).card := by
  by_cases hz : (base φ).1.1=0
  · have ha : answer φ=((base φ).1.2.2==0) := by
      simp only [answer,deterministic_eq,ite_eq_left hz]
    simp only [decide,ite_eq_left hz,ha,filter_true,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
    omega
  · have hh := RandomizedCoalitionCorrect.correct_count F p hF (ActualSATPhysicalHardness.compile φ)
        (answer φ) (local_spec φ hz)
    convert hh using 2
    congr 1
    apply congrArg Finset.card
    ext tape
    simp only [mem_filter,mem_univ,true_and,decide,ite_eq_right hz]

end
end SourceCountingReduction.RandomizedSATPhysicalHardness

namespace SourceCountingReduction.RandomizedSATPhysicalHardness
open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM RationalInterpolationRuntime Finset
set_option maxHeartbeats 1000000
attribute [local irreducible] decide coins

/-- Prefix padding to an ordinary polynomial random-bit budget. -/
def padded (F : SharedPhysicalQuery.Query × List Bool → Fraction) (p : Polynomial Nat)
    (z : CNF Nat × List Bool) : Bool := decide F p (z.1,z.2.take (coins p z.1))

theorem padded_polytime (F : SharedPhysicalQuery.Query × List Bool → Fraction) (p : Polynomial Nat)
    (hF : ComputableInPolyTime F SeededPhysicalMedian.evaluatorEncoding fractionEncoding) :
    ComputableInPolyTime (padded F p) (encPair encCNF encBits) encBool := by
  have hc := coins_polytime p
  unfold padded
  exact (decide_polytime F p hF).comp (by fun_prop)

noncomputable section
attribute [local instance] Classical.propDecidable

theorem padded_correct_count (F : SharedPhysicalQuery.Query × List Bool → Fraction) (p : Polynomial Nat)
    (hF : RandomizedPhysicalEvaluator.Correct F p) (φ : CNF Nat) (K : Nat) (hK : coins p φ≤K) :
    2*2^K≤3*(univ.filter (fun tape : Fin K → Bool=>padded F p (φ,List.ofFn tape)=answer φ)).card := by
  change 2*2^K≤3*(univ.filter (fun tape : Fin K → Bool=>
    decide F p (φ,(List.ofFn tape).take (coins p φ))=answer φ)).card
  rw [Cslib.BitString.card_filter_take hK (fun bits=>decide F p (φ,bits)=answer φ)]
  have hh := Nat.mul_le_mul_left (2^(K-coins p φ)) (correct_count F p hF φ)
  have he : 2^K=2^(K-coins p φ)*2^(coins p φ) := by rw [←pow_add,Nat.sub_add_cancel hK]
  rw [he]
  nlinarith

theorem SAT_mem_BPP (F : SharedPhysicalQuery.Query × List Bool → Fraction) (p : Polynomial Nat)
    (hcorrect : RandomizedPhysicalEvaluator.Correct F p)
    (htime : ComputableInPolyTime F SeededPhysicalMedian.evaluatorEncoding fractionEncoding) : SAT∈BPP encCNF := by
  obtain ⟨q,hq⟩ := (coins_polytime p).polyBounded.exists_polynomial
  refine ⟨q,padded F p,padded_polytime F p htime,fun φ=>⟨?_,?_⟩⟩
  · intro hφ
    have ha : answer φ=true := (answer_correct φ).mpr hφ
    simpa only [ha] using padded_correct_count F p hcorrect φ _ (hq φ)
  · intro hφ
    have ha : answer φ=false := by
      cases h : answer φ
      · rfl
      · exact (hφ ((answer_correct φ).mp h)).elim
    simpa only [ha] using padded_correct_count F p hcorrect φ _ (hq φ)

end
end SourceCountingReduction.RandomizedSATPhysicalHardness

namespace SourceCountingReduction.RandomizedSATPhysicalHardness
open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM RationalInterpolationRuntime

theorem NP_subset_BPP (F : SharedPhysicalQuery.Query × List Bool → Fraction) (p : Polynomial Nat)
    (hcorrect : RandomizedPhysicalEvaluator.Correct F p)
    (htime : ComputableInPolyTime F SeededPhysicalMedian.evaluatorEncoding fractionEncoding)
    {α : Type} (enc : α ↪ List Bool) : NP enc⊆BPP enc := by
  intro A hA
  exact (CookLevin.SAT_npComplete.2 enc A hA).mem_BPP (SAT_mem_BPP F p hcorrect htime)

#print axioms decide_polytime
#print axioms correct_count
#print axioms SAT_mem_BPP
#print axioms NP_subset_BPP
end SourceCountingReduction.RandomizedSATPhysicalHardness
