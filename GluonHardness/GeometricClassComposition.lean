import GluonHardness.GeometricRandomDecision
import GluonHardness.GeometricLineGraph
import Complexity.Computability.Complexity.CookLevin.Completeness

/-! Composition at the graph-source boundary. The geometric oracle contract is
only used on the explicitly constructed rational queries. -/
namespace GeometricHamiltonian.BinaryReduction
open Turing.MultiTapeTM GeometricHamiltonian.Labels Cslib Cslib.Complexity Cslib.Logic.PL
open Finset SourceCountingReduction RationalInterpolationRuntime
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1500000
attribute [local irreducible] coins randomRun encode run Labels.hamiltonian

structure GraphSource where
  compile : CNF ℕ → Graph
  runtime : ComputableInPolyTime compile encCNF graphEnc
  spec (φ : CNF ℕ) : ∃ m,3≤m ∧ ∃ G : Labels m,compile φ=encode G ∧
    (G.labeledLine.IsHamiltonian ↔ φ.Satisfiable)

def AccurateKernel (F : Query → Fraction) :=
  ∀ {m : ℕ} (G : Labels m),3≤m → ∀ i : Nodes m,correctAt G i (F (query (encode G) i))

theorem deterministic_class (s : GraphSource) (F : Query → Fraction)
    (ht : ComputableInPolyTime F queryEnc fractionEncoding) (ha : AccurateKernel F)
    {α : Type} (enc : α ↪ List Bool) : P enc=NP enc := by
  apply CookLevin.SAT_npComplete.P_eq_NP_of_mem_P _ enc
  refine ⟨fun φ => run F (s.compile φ),(run_polytime F ht).comp s.runtime,?_⟩
  intro φ
  obtain ⟨m,hm,G,he,hs⟩ := s.spec φ
  change φ.Satisfiable ↔ run F (s.compile φ)=true
  rw [he]
  exact hs.symm.trans ((G.line_hamiltonian hm).symm.trans
    (run_correct G hm F (fun i hi => (ha G hm ⟨i,hi⟩).1) (fun i hi => (ha G hm ⟨i,hi⟩).2)).symm)

noncomputable section
def RandomAccurateKernel (F : Query×List Bool → Fraction) (p : Polynomial ℕ) :=
  ∀ {m : ℕ} (G : Labels m),3≤m → ∀ i : Nodes m,let q := query (encode G) i
    2*2^(needed p q)≤3*(univ.filter (fun s : Fin (needed p q) → Bool =>
      correctAt G i (F (q,List.ofFn s)))).card

private theorem padded_count (run : List Bool → Bool) (v : Bool)
    (n K : ℕ) (hn : n≤K)
    (h : 2*2^n≤3*(univ.filter (fun s : Fin n → Bool => run (List.ofFn s)=v)).card) :
    2*2^K≤3*(univ.filter (fun s : Fin K → Bool => run ((List.ofFn s).take n)=v)).card := by
  rw [BitString.card_filter_take hn (fun s => run s=v)]
  have hh := Nat.mul_le_mul_left (2^(K-n)) h
  rw [show 2^K=2^(K-n)*2^n by rw [←pow_add,Nat.sub_add_cancel hn]]
  nlinarith

def satRun (s : GraphSource) (F : Query×List Bool → Fraction) (p : Polynomial ℕ) (x : CNF ℕ×List Bool) :=
  randomRun F p (s.compile x.1,x.2.take (coins p (s.compile x.1)))

theorem randomized_class (s : GraphSource) (F : Query×List Bool → Fraction) (p : Polynomial ℕ)
    (ht : ComputableInPolyTime F seededEnc fractionEncoding) (ha : RandomAccurateKernel F p)
    {α : Type} (enc : α ↪ List Bool) : NP enc⊆BPP enc := by
  have hn := (coins_time p).comp s.runtime
  have native : ComputableInPolyTime (satRun s F p) (encPair encCNF encBits) encBool := by
    have harg : ComputableInPolyTime (fun x : CNF ℕ×List Bool =>
        (s.compile x.1,x.2.take (coins p (s.compile x.1)))) (encPair encCNF encBits) (encPair graphEnc encBits) := by
      have hcomp := s.runtime.comp (ComputableInPolyTime.fst encCNF encBits)
      have hcnt := (coins_time p).comp hcomp
      apply hcomp.prod; fun_prop
    exact (random_time F p ht).comp harg
  obtain ⟨b,hb⟩ := hn.polyBounded.exists_polynomial
  have sat : SAT∈BPP encCNF := by
    refine ⟨b,satRun s F p,native,fun φ => ?_⟩
    obtain ⟨m,hm,G,he,hs⟩ := s.spec φ
    have eq : G.hamiltonian↔φ.Satisfiable := (G.line_hamiltonian hm).trans hs
    have hc := random_count G F p hm (ha G hm)
    have hb' := hb φ
    change coins p (s.compile φ)≤b.eval (encCNF φ).length at hb'
    rw [he] at hb'
    have hh := padded_count (fun tape => randomRun F p (encode G,tape))
      (decide G.hamiltonian) _ _ hb' hc
    constructor
    · intro hφ
      have hg : G.hamiltonian := eq.mpr hφ
      simpa only [BoundedErrorAt,satRun,he,decide_eq_true hg] using hh
    · intro hφ
      have hg : ¬G.hamiltonian := fun h => hφ (eq.mp h)
      simpa only [BoundedErrorAt,satRun,he,decide_eq_false hg] using hh
  intro A hA
  exact (CookLevin.SAT_npComplete.2 enc A hA).mem_BPP sat

end
end GeometricHamiltonian.BinaryReduction
