import GluonHardness.ISRegularizerCounting
import GluonHardness.CNFOrderedCountingGraph
import GluonHardness.ISRegularizerSemantics

/-! Exact finite counting semantics of the executed degree-deficit compiler. -/
noncomputable section
namespace SourceCountingReduction.ISRegularizerCountingGraph
open scoped BigOperators
open EncodedCNFIndependent EncodedISRegularizer CNFIndependentGraph
open CNFOrderedCountingGraph ISRegularizerSemantics

variable (N : Nat) (es : List Edge) (h : Valid N es) (K : Nat)

def selectionsEquiv (N D : Nat) : (Fin (N+5*D) → Bool) ≃ (IndependentSetRegularizer.Vertex N D → Bool) where
  toFun s v := s (ISRegularizerSemantics.number v)
  invFun s v := s ((ISRegularizerSemantics.numbering N D).symm v)
  left_inv s := by funext v; exact congrArg s ((ISRegularizerSemantics.numbering N D).apply_symm_apply v)
  right_inv s := by funext v; exact congrArg s ((ISRegularizerSemantics.numbering N D).symm_apply_apply v)

theorem selectionsEquiv_eq (N D : Nat) (s : Fin (N+5*D) → Bool) :
    selectionsEquiv N D s=(fun v=>CNFOrderedCountingGraph.extend s (ISRegularizerSemantics.number v).val) := by
  funext v
  exact (extend_val s (ISRegularizerSemantics.number v)).symm

def saturatedEquiv :
    Sets (N+5*(deficits N es).length) (EncodedISRegularizer.graph N es) (K+2*(deficits N es).length) ≃
    ISRegularizerCounting.Saturated (left N es h) (right N es h) (attach N es) K :=
  Equiv.subtypeEquiv (selectionsEquiv N (deficits N es).length) (fun s=>by
    rw [selectionsEquiv_eq]
    exact and_congr (ISRegularizerSemantics.independent_iff N es h (CNFOrderedCountingGraph.extend s))
      (congrArg (fun n=>n=K+2*(deficits N es).length)
        (totalSize_number N (deficits N es).length (CNFOrderedCountingGraph.extend s)).symm).to_iff)

theorem base_independent (s : Fin N → Bool) :
    EdgeIndependent es (CNFOrderedCountingGraph.extend s) ↔
      ∀j : Fin es.length,¬(s (left N es h j)=true ∧ s (right N es h j)=true) := by
  constructor
  · intro hs j
    have hh := hs _ (List.get_mem es j)
    change ¬(CNFOrderedCountingGraph.extend s (left N es h j).val=true ∧
      CNFOrderedCountingGraph.extend s (right N es h j).val=true) at hh
    simpa only [extend_val] using hh
  · intro hs e he
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp he
    change ¬(CNFOrderedCountingGraph.extend s (left N es h j).val=true ∧
      CNFOrderedCountingGraph.extend s (right N es h j).val=true)
    simpa only [extend_val] using hs j

theorem base_size (s : Fin N → Bool) :
    selectedCount N (CNFOrderedCountingGraph.extend s)=∑i : Fin N,if s i then 1 else 0 := by
  simp only [selectedCount_eq_sum,extend_val]

def baseEquiv : Sets N es K ≃ ISRegularizerCounting.Base (left N es h) (right N es h) K :=
  Equiv.subtypeEquivRight (fun s=>and_congr (base_independent N es h s)
    (congrArg (fun n=>n=K) (base_size N s)).to_iff)

variable (bound : ∀s : Fin N → Bool,EdgeIndependent es (CNFOrderedCountingGraph.extend s) →
  selectedCount N (CNFOrderedCountingGraph.extend s)≤K)
include h bound

theorem cardinality : count (N+5*(deficits N es).length) (EncodedISRegularizer.graph N es)
    (K+2*(deficits N es).length)=
    ∑s : Sets N es K,∏d : Fin (deficits N es).length,if s.val (attach N es d) then 1 else 3 := by
  rw [count,Fintype.card_congr (saturatedEquiv N es h K)]
  have hb (s : Fin N → Bool) (hs : ∀j,¬(s (left N es h j)=true ∧ s (right N es h j)=true)) :
      (∑i : Fin N,if s i then 1 else 0)≤K := by
    rw [←base_size N s]
    exact bound s ((base_independent N es h s).mpr hs)
  rw [ISRegularizerCounting.cardinality _ _ _ _ hb]
  exact (Equiv.sum_comp (baseEquiv N es h K)
    (fun s=>∏d : Fin (deficits N es).length,if s.val (attach N es d) then 1 else 3)).symm

theorem constant_factor (A : Nat)
    (ha : ∀s : Sets N es K,Fintype.card {d : Fin (deficits N es).length // s.val (attach N es d)=false}=A) :
    count (N+5*(deficits N es).length) (EncodedISRegularizer.graph N es)
      (K+2*(deficits N es).length)=3^A*count N es K := by
  rw [cardinality N es h K bound]
  have hp (s : Sets N es K) :
      (∏d : Fin (deficits N es).length,if s.val (attach N es d) then 1 else 3)=3^A := by
    have he (d : Fin (deficits N es).length) :
        (if s.val (attach N es d) then 1 else 3)=3^(if s.val (attach N es d)=false then 1 else 0) := by
      cases s.val (attach N es d) <;> simp
    simp_rw [he]
    rw [Finset.prod_pow_eq_pow_sum]
    have hc : (∑d : Fin (deficits N es).length,if s.val (attach N es d)=false then 1 else 0)=A := by
      rw [←ha s,Fintype.card_subtype]
      simp only [Finset.card_eq_sum_ones,Finset.sum_filter]
    rw [hc]
  simp_rw [hp]
  simp [count,Nat.mul_comm]

#print axioms constant_factor
end SourceCountingReduction.ISRegularizerCountingGraph
