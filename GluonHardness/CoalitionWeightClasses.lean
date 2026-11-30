import GluonHardness.CoalitionOrientedGraphCompiler
import GluonHardness.ClassedWeightEvaluation

namespace CoalitionWeightClasses
open CoalitionGraphCompiler

def weights (C : Int) : Fin 7 → Int := ![C,1,-3*C,2*C,-2*C,-8*C,-C]

def classify (C a : Int) : Fin 7 :=
  if a=C then 0 else if a=1 then 1 else if a=(-3*C) then 2 else
  if a=2*C then 3 else if a=(-2*C) then 4 else if a=(-8*C) then 5 else 6

theorem classify_correct (C a : Int) (h : a=C ∨ a=1 ∨ a=(-3*C) ∨ a=2*C ∨
    a=(-2*C) ∨ a=(-8*C) ∨ a=(-C)) : weights C (classify C a)=a := by
  unfold classify
  split_ifs <;> simp_all [weights]

theorem weights_ne_zero (C : Int) (hC : 0<C) : ∀ t,weights C t≠0 := by
  intro t
  fin_cases t <;> norm_num [weights] <;> omega

theorem wheel_weight (C : Int) (a : WeightedEdge (Fin 7)) (ha : a∈wheelEdges C) :
    a.2.2=C ∨ a.2.2=1 ∨ a.2.2=(-3*C) := by
  simp only [wheelEdges,List.mem_append,List.mem_ofFn,List.mem_singleton] at ha
  rcases ha with (⟨i,rfl⟩ | ⟨i,rfl⟩) | rfl <;> simp

theorem chain_weight (a : WeightedEdge (Fin 14)) (ha : a∈chainEdges) :
    a.2.2=2 ∨ a.2.2=(-2) ∨ a.2.2=(-8) ∨ a.2.2=(-1) := by
  have h : chainEdges.all (fun a => decide (a.2.2=2 ∨ a.2.2=(-2) ∨
      a.2.2=(-8) ∨ a.2.2=(-1)))=true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h a ha)

theorem compiled_weight {N M : Nat} (left right : Fin M → Fin N)
    (lp rp : Fin M → Fin 3) (C : Int) (a : WeightedEdge (Vertex N M))
    (ha : a∈CoalitionOrientedGraphCompiler.compile left right lp rp C) :
    a.2.2=C ∨ a.2.2=1 ∨ a.2.2=(-3*C) ∨ a.2.2=2*C ∨
      a.2.2=(-2*C) ∨ a.2.2=(-8*C) ∨ a.2.2=(-C) := by
  rw [CoalitionOrientedGraphCompiler.compile,List.mem_append] at ha
  rcases ha with ha | ha
  · obtain ⟨xs,hxs,ha⟩ := List.mem_flatten.mp ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hxs
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    have hw := wheel_weight C b hb
    simpa only [mapEdge,one_mul] using hw.imp_right (fun h => h.imp_right Or.inl)
  · obtain ⟨xs,hxs,ha⟩ := List.mem_flatten.mp ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hxs
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    rcases chain_weight b hb with h | h | h | h <;> simp [mapEdge,h] <;> omega

#print axioms classify_correct
#print axioms weights_ne_zero
#print axioms compiled_weight

def vertexEquiv (N M : Nat) : Vertex N M ≃ Fin (N*7+M*10) :=
  (Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv

def graph {N M : Nat} (left right : Fin M → Fin N) (lp rp : Fin M → Fin 3) (C : Int) :
    SubdivisionInterpolation.EdgeList (N*7+M*10)
      (CoalitionOrientedGraphCompiler.compile left right lp rp C).length where
  left i := vertexEquiv N M ((CoalitionOrientedGraphCompiler.compile left right lp rp C).get i).1
  right i := vertexEquiv N M ((CoalitionOrientedGraphCompiler.compile left right lp rp C).get i).2.1

def classes {N M : Nat} (left right : Fin M → Fin N) (lp rp : Fin M → Fin 3) (C : Int) :
    Fin (CoalitionOrientedGraphCompiler.compile left right lp rp C).length → Fin 7 :=
  fun i => classify C ((CoalitionOrientedGraphCompiler.compile left right lp rp C).get i).2.2

theorem classes_correct {N M : Nat} (left right : Fin M → Fin N)
    (lp rp : Fin M → Fin 3) (C : Int)
    (i : Fin (CoalitionOrientedGraphCompiler.compile left right lp rp C).length) :
    weights C (classes left right lp rp C i)=
      ((CoalitionOrientedGraphCompiler.compile left right lp rp C).get i).2.2 :=
  classify_correct C _ (compiled_weight left right lp rp C _ (List.get_mem _ i))

theorem score_correct {N M : Nat} (left right : Fin M → Fin N)
    (lp rp : Fin M → Fin 3) (C : Int) (c : Fin (N*7+M*10) → Fin 64) :
    ClassedWeightEvaluation.weightedScore (graph left right lp rp C)
      (classes left right lp rp C) (weights C) c=
      score (CoalitionOrientedGraphCompiler.compile left right lp rp C) (c∘vertexEquiv N M) := by
  let es := CoalitionOrientedGraphCompiler.compile left right lp rp C
  have hlist : (es.map (fun a => a.2.2*CoalitionLocalGadget.eqWeight
      (c (vertexEquiv N M a.1)) (c (vertexEquiv N M a.2.1)))).sum=
      ∑ i : Fin es.length,(es.get i).2.2*CoalitionLocalGadget.eqWeight
        (c (vertexEquiv N M (es.get i).1)) (c (vertexEquiv N M (es.get i).2.1)) := by
    conv_lhs => rw [← List.ofFn_get es,List.map_ofFn,List.sum_ofFn]
    rfl
  unfold ClassedWeightEvaluation.weightedScore
  change _=(es.map _).sum
  simp only [Function.comp_apply]
  rw [hlist]
  apply Finset.sum_congr rfl
  intro i _
  rw [classes_correct]
  simp [graph,es,CoalitionLocalGadget.eqWeight]
  rfl

#print axioms classes_correct
#print axioms score_correct

theorem score_threshold_equivalence {N M : Nat} (left right : Fin M → Fin N)
    (lp rp : Fin M → Fin 3) (C K : Int) (hC : (N : Int)<C) (hK : 0≤K) :
    (∃ c : Fin (N*7+M*10) → Fin 64,
      C*(3*(N : Int)+16*(M : Int))+K≤ClassedWeightEvaluation.weightedScore
        (graph left right lp rp C) (classes left right lp rp C) (weights C) c) ↔
    (∃ s : Fin N → Bool,(∀ j,¬(s (left j)=true ∧ s (right j)=true)) ∧
      K≤∑ i : Fin N,if s i then (1 : Int) else 0) := by
  rw [← CoalitionOrientedGraphCompiler.threshold_equivalence left right lp rp C K hC hK]
  constructor
  · rintro ⟨c,hc⟩
    exact ⟨c∘vertexEquiv N M,by simpa only [score_correct] using hc⟩
  · rintro ⟨c,hc⟩
    refine ⟨c∘(vertexEquiv N M).symm,?_⟩
    rw [score_correct]
    simpa only [Function.comp_def,Equiv.symm_apply_apply] using hc

noncomputable def recoveredPartition {N M : Nat} (left right : Fin M → Fin N)
    (lp rp : Fin M → Fin 3) (C : Int) (x : Rat) : Rat :=
  let E := (CoalitionOrientedGraphCompiler.compile left right lp rp C).length
  (∏ i : Fin E,(x^(weights C (classes left right lp rp C i))-1)/64)*
    ClassedWeightEvaluation.decodeCounts E (fun t => ClassedWeightEvaluation.transform (x^(weights C t)))
      (fun i => (ClassedSubdivision.count (graph left right lp rp C)
        (classes left right lp rp C) (E+1) (i.val+1) : Rat))

/-- Explicit finite subdivision counts decide independent-set size on the
source graph. Planarity, uniform machine cost, and source NP hardness remain
separate obligations; this is a finite arithmetic equivalence. -/
theorem independent_set_from_counts {N M : Nat} (left right : Fin M → Fin N)
    (lp rp : Fin M → Fin 3) (hN : 0<N) (C K : Int) (hC : (N : Int)<C) (hK : 0≤K)
    (x : Rat) (hx : 1<x) (hcard : (64 : Rat)^(N*7+M*10)<x) :
    (x^(C*(3*(N : Int)+16*(M : Int))+K)≤recoveredPartition left right lp rp C x) ↔
      (∃ s : Fin N → Bool,(∀ j,¬(s (left j)=true ∧ s (right j)=true)) ∧
        K≤∑ i : Fin N,if s i then (1 : Int) else 0) := by
  have he : 0<(CoalitionOrientedGraphCompiler.compile left right lp rp C).length := by
    rw [CoalitionOrientedGraphCompiler.edge_count]
    omega
  have hw := weights_ne_zero C (lt_of_le_of_lt (Int.natCast_nonneg N) hC)
  unfold recoveredPartition
  rw [ClassedWeightEvaluation.decide_score_from_counts _ _ he _ _ x hx hcard hw]
  exact score_threshold_equivalence left right lp rp C K hC hK

#print axioms score_threshold_equivalence
#print axioms independent_set_from_counts
end CoalitionWeightClasses
