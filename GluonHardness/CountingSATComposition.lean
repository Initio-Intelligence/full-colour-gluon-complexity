import GluonHardness.ActualCountingEmptyBranch
import GluonHardness.RandomizedCountingSampleBatchCorrect

/-! Executed #SAT postprocessing, with the zero-source branch and whole-output
randomized success. The physical batch compiler and its nonzero-source count
identity remain explicit premises, discharged by the separate graph compiler. -/
namespace SourceCountingReduction.CountingSATComposition
open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM RationalInterpolationRuntime
open PhysicalAccuracyExtension Finset
set_option maxHeartbeats 1000000
attribute [local irreducible] ActualSATCubicCounting.compile ActualSATCubicCounting.postprocess
  ActualCountingSampleBatch.recover RandomizedCountingSampleBatch.count

def recover (batch : CNF Nat→ActualCountingSampleBatch.Input)
    (f : SharedPhysicalQuery.Query→Fraction) (φ : CNF Nat) : Nat :=
  if (ActualSATCubicCounting.compile φ).1=0 then ActualCountingEmptyBranch.recover φ
  else ActualSATCubicCounting.postprocess (φ,ActualCountingSampleBatch.recover f (batch φ))

def randomized (batch : CNF Nat→ActualCountingSampleBatch.Input)
    (F : SharedPhysicalQuery.Query×List Bool→Fraction) (p : Polynomial Nat)
    (z : CNF Nat×List Bool) : Nat :=
  if (ActualSATCubicCounting.compile z.1).1=0 then ActualCountingEmptyBranch.recover z.1
  else ActualSATCubicCounting.postprocess (z.1,RandomizedCountingSampleBatch.count F p (batch z.1,z.2))

def coins (batch : CNF Nat→ActualCountingSampleBatch.Input) (p : Polynomial Nat) (φ : CNF Nat) : Nat :=
  RandomizedCountingSampleBatch.coins p (batch φ)

theorem vertexCount_polytime : ComputableInPolyTime
    (fun φ : CNF Nat=>(ActualSATCubicCounting.compile φ).1) encCNF encUnary :=
  (ComputableInPolyTime.fst _ _).comp ActualSATCubicCounting.compile_polytime

theorem recover_polytime (batch : CNF Nat→ActualCountingSampleBatch.Input)
    (hb : ComputableInPolyTime batch encCNF ActualCountingSampleBatch.inputEncoding)
    (f : SharedPhysicalQuery.Query→Fraction)
    (hf : ComputableInPolyTime f SharedPhysicalQueryRuntime.queryEncoding fractionEncoding) :
    ComputableInPolyTime (recover batch f) encCNF encNat := by
  have hv := vertexCount_polytime
  have hc := (ActualCountingSampleBatch.recover_polytime f hf).comp hb
  have hp := ActualSATCubicCounting.postprocess_polytime.comp (ComputableInPolyTime.id'.prod hc)
  unfold recover
  fun_prop

theorem randomized_polytime (batch : CNF Nat→ActualCountingSampleBatch.Input)
    (hb : ComputableInPolyTime batch encCNF ActualCountingSampleBatch.inputEncoding)
    (F : SharedPhysicalQuery.Query×List Bool→Fraction) (p : Polynomial Nat)
    (hF : ComputableInPolyTime F SeededPhysicalMedian.evaluatorEncoding fractionEncoding) :
    ComputableInPolyTime (randomized batch F p) (encPair encCNF encBits) encNat := by
  have hv := vertexCount_polytime.comp (ComputableInPolyTime.fst encCNF encBits)
  have he := ActualCountingEmptyBranch.recover_polytime.comp (ComputableInPolyTime.fst encCNF encBits)
  have harg : ComputableInPolyTime (fun z : CNF Nat×List Bool=>(batch z.1,z.2))
      (encPair encCNF encBits) (encPair ActualCountingSampleBatch.inputEncoding encBits) :=
    (hb.comp (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _)
  have hc := (RandomizedCountingSampleBatch.count_polytime F p hF).comp harg
  have hp := ActualSATCubicCounting.postprocess_polytime.comp
    ((ComputableInPolyTime.fst encCNF encBits).prod hc)
  unfold randomized
  fun_prop

theorem coins_polytime (batch : CNF Nat→ActualCountingSampleBatch.Input)
    (hb : ComputableInPolyTime batch encCNF ActualCountingSampleBatch.inputEncoding) (p : Polynomial Nat) :
    ComputableInPolyTime (coins batch p) encCNF encUnary :=
  (RandomizedCountingSampleBatch.coins_polytime p).comp hb

theorem recover_correct_local (batch : CNF Nat→ActualCountingSampleBatch.Input)
    (φ : CNF Nat) (f : SharedPhysicalQuery.Query→Fraction)
    (hspec : (ActualSATCubicCounting.compile φ).1≠0 →
      (∀q∈ActualCountingSampleBatch.queries (batch φ),Accurate q (f q)) →
      ActualCountingSampleBatch.recover f (batch φ)=
        CNFOrderedCountingGraph.count (ActualSATCubicCounting.compile φ).1
          (ActualSATCubicCounting.compile φ).2.1 (ActualSATCubicCounting.compile φ).2.2)
    (hf : (ActualSATCubicCounting.compile φ).1≠0 →
      ∀q∈ActualCountingSampleBatch.queries (batch φ),Accurate q (f q)) :
    recover batch f φ=SharpSAT φ := by
  by_cases hz : (ActualSATCubicCounting.compile φ).1=0
  · simpa only [recover,if_pos hz] using ActualCountingEmptyBranch.recover_correct φ hz
  · simp only [recover,if_neg hz,hspec hz (hf hz)]
    exact ActualSATCubicCounting.postprocess_correct φ

theorem SharpSAT_polytime (batch : CNF Nat→ActualCountingSampleBatch.Input)
    (hb : ComputableInPolyTime batch encCNF ActualCountingSampleBatch.inputEncoding)
    (f : SharedPhysicalQuery.Query→Fraction)
    (ht : ComputableInPolyTime f SharedPhysicalQueryRuntime.queryEncoding fractionEncoding)
    (hspec : ∀φ,(ActualSATCubicCounting.compile φ).1≠0 →
      (∀q∈ActualCountingSampleBatch.queries (batch φ),Accurate q (f q)) →
      ActualCountingSampleBatch.recover f (batch φ)=
        CNFOrderedCountingGraph.count (ActualSATCubicCounting.compile φ).1
          (ActualSATCubicCounting.compile φ).2.1 (ActualSATCubicCounting.compile φ).2.2)
    (hgood : ∀φ,(ActualSATCubicCounting.compile φ).1≠0 →
      ∀q∈ActualCountingSampleBatch.queries (batch φ),Accurate q (f q)) :
    ComputableInPolyTime SharpSAT encCNF encNat := by
  have he : recover batch f=SharpSAT :=
    funext (fun φ=>recover_correct_local batch φ f (hspec φ) (hgood φ))
  rw [←he]
  exact recover_polytime batch hb f ht

noncomputable section
attribute [local instance] Classical.propDecidable

theorem randomized_correct_local (batch : CNF Nat→ActualCountingSampleBatch.Input)
    (F : SharedPhysicalQuery.Query×List Bool→Fraction) (p : Polynomial Nat) (φ : CNF Nat)
    (hspec : (ActualSATCubicCounting.compile φ).1≠0 → ∀f : SharedPhysicalQuery.Query→Fraction,
      (∀q∈ActualCountingSampleBatch.queries (batch φ),Accurate q (f q)) →
      ActualCountingSampleBatch.recover f (batch φ)=
        CNFOrderedCountingGraph.count (ActualSATCubicCounting.compile φ).1
          (ActualSATCubicCounting.compile φ).2.1 (ActualSATCubicCounting.compile φ).2.2)
    (hF : (ActualSATCubicCounting.compile φ).1≠0 → ∀q∈ActualCountingSampleBatch.queries (batch φ),
      2*2^(RandomizedPhysicalEvaluator.coinCount p q)≤3*(univ.filter
        (fun tape : Fin (RandomizedPhysicalEvaluator.coinCount p q)→Bool=>Accurate q (F (q,List.ofFn tape)))).card) :
    2*2^(coins batch p φ)≤3*(univ.filter (fun tape : Fin (coins batch p φ)→Bool=>
      randomized batch F p (φ,List.ofFn tape)=SharpSAT φ)).card := by
  by_cases hz : (ActualSATCubicCounting.compile φ).1=0
  · simp only [randomized,if_pos hz,ActualCountingEmptyBranch.recover_correct φ hz,
      filter_true,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
    omega
  · have hh := RandomizedCountingSampleBatch.correct_count_local F p (batch φ) _ (hF hz) (hspec hz)
    apply hh.trans
    apply Nat.mul_le_mul_left 3
    apply Finset.card_le_card
    intro tape ht
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at ht ⊢
    change RandomizedCountingSampleBatch.count F p (batch φ,List.ofFn tape)=
      CNFOrderedCountingGraph.count (ActualSATCubicCounting.compile φ).1
        (ActualSATCubicCounting.compile φ).2.1 (ActualSATCubicCounting.compile φ).2.2 at ht
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    simp only [randomized,if_neg hz]
    exact (congrArg (fun n=>ActualSATCubicCounting.postprocess (φ,n)) ht).trans
      (ActualSATCubicCounting.postprocess_correct φ)

theorem SharpSAT_mem_FBPP (batch : CNF Nat→ActualCountingSampleBatch.Input)
    (hb : ComputableInPolyTime batch encCNF ActualCountingSampleBatch.inputEncoding)
    (F : SharedPhysicalQuery.Query×List Bool→Fraction) (p : Polynomial Nat)
    (hF : ComputableInPolyTime F SeededPhysicalMedian.evaluatorEncoding fractionEncoding)
    (hspec : ∀φ,(ActualSATCubicCounting.compile φ).1≠0 → ∀f : SharedPhysicalQuery.Query→Fraction,
      (∀q∈ActualCountingSampleBatch.queries (batch φ),Accurate q (f q)) →
      ActualCountingSampleBatch.recover f (batch φ)=
        CNFOrderedCountingGraph.count (ActualSATCubicCounting.compile φ).1
          (ActualSATCubicCounting.compile φ).2.1 (ActualSATCubicCounting.compile φ).2.2)
    (hgood : ∀φ,(ActualSATCubicCounting.compile φ).1≠0 → ∀q∈ActualCountingSampleBatch.queries (batch φ),
      2*2^(RandomizedPhysicalEvaluator.coinCount p q)≤3*(univ.filter
        (fun tape : Fin (RandomizedPhysicalEvaluator.coinCount p q)→Bool=>Accurate q (F (q,List.ofFn tape)))).card) :
    SharpSAT∈ExactCountingClasses.FBPP encCNF :=
  ExactCountingClasses.mem_FBPP_of_variable_budget encCNF SharpSAT (coins batch p)
    (randomized batch F p) (coins_polytime batch hb p) (randomized_polytime batch hb F p hF)
    (fun φ=>randomized_correct_local batch F p φ (hspec φ) (hgood φ))

end
#print axioms recover_correct_local
#print axioms SharpSAT_mem_FBPP
end SourceCountingReduction.CountingSATComposition
