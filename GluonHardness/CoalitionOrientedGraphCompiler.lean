import GluonHardness.CoalitionDecisionReduction

/-! Right-reversed boundary attachment for an oriented edge band. The original
score compiler remains unchanged; this variant has its own exact certificates. -/
namespace CoalitionOrientedGraphCompiler
open CoalitionLocalGadget CoalitionGraphCompiler
open scoped BigOperators

/-- On the right endpoint the boundary order is reversed. -/
def edgeNode {N M : Nat} (left right : Fin M → Fin N) (lp rp : Fin M → Fin 3)
    (j : Fin M) : Fin 14 → Vertex N M :=
  ![wheelNode (left j) (corner (lp j)),wheelNode (left j) (corner (nextCorner (lp j))),
    .inr (j,0),.inr (j,1),.inr (j,2),.inr (j,3),
    wheelNode (right j) (corner (nextCorner (rp j))),wheelNode (right j) (corner (rp j)),
    .inr (j,4),.inr (j,5),.inr (j,6),.inr (j,7),.inr (j,8),.inr (j,9)]

def compile {N M : Nat} (left right : Fin M → Fin N) (lp rp : Fin M → Fin 3) (C : Int) :
    List (WeightedEdge (Vertex N M)) :=
  (List.ofFn (fun i : Fin N => (wheelEdges C).map (mapEdge (wheelNode i) 1))).flatten++
  (List.ofFn (fun j : Fin M => chainEdges.map (mapEdge (edgeNode left right lp rp j) C))).flatten

theorem compile_score {N M : Nat} {α : Type*} [DecidableEq α]
    (left right : Fin M → Fin N) (lp rp : Fin M → Fin 3) (C : Int) (c : Vertex N M → α) :
    score (compile left right lp rp C) c=
      globalScore (fun i => c∘wheelNode i) (fun j => c∘edgeNode left right lp rp j) C := by
  simp only [compile,score_append,score_flatten,List.map_ofFn,List.sum_ofFn,Function.comp_apply,
    score_map,one_mul,CoalitionGraphCompiler.wheel_score,chain_score]
  simp only [globalScore,globalBase,globalBonus,vertexScore,Finset.sum_add_distrib,← Finset.mul_sum]
  ring

theorem compile_wiring {N M : Nat} {α : Type*}
    (left right : Fin M → Fin N) (lp rp : Fin M → Fin 3) (c : Vertex N M → α) (j : Fin M) :
    c (edgeNode left right lp rp j 0)=c (wheelNode (left j) (corner (lp j))) ∧
    c (edgeNode left right lp rp j 1)=c (wheelNode (left j) (corner (nextCorner (lp j)))) ∧
    c (edgeNode left right lp rp j 6)=c (wheelNode (right j) (corner (nextCorner (rp j)))) ∧
    c (edgeNode left right lp rp j 7)=c (wheelNode (right j) (corner (rp j))) := by
  simp [edgeNode]

theorem edge_count {N M : Nat} (left right : Fin M → Fin N) (lp rp : Fin M → Fin 3) (C : Int) :
    (compile left right lp rp C).length=13*N+37*M := by
  simp [compile,wheelEdges,chainEdges,betaEdges,alphaEdges,List.length_flatten,List.map_ofFn,List.sum_ofFn]
  omega

def localEdges {N M : Nat} (s : Fin N → Bool) (left right : Fin M → Fin N)
    (lp rp : Fin M → Fin 3) : Fin M → Fin 14 → Fin 64 := fun j =>
  edgeColors (wheelColors (s (left j)) (corner (lp j)))
    (wheelColors (s (left j)) (corner (nextCorner (lp j))))
    (wheelColors (s (right j)) (corner (nextCorner (rp j))))
    (wheelColors (s (right j)) (corner (rp j)))

theorem local_edge_score {N M : Nat} (s : Fin N → Bool) (left right : Fin M → Fin N)
    (lp rp : Fin M → Fin 3) (j : Fin M) (hi : ¬(s (left j)=true ∧ s (right j)=true)) :
    edgeScore (localEdges s left right lp rp j)=16 := by
  apply edge_colors_score
  intro ⟨hl,hr⟩
  apply hi
  exact ⟨(wheel_boundary _ _).mp hl,(wheel_boundary _ _).mp hr.symm⟩

def witness {N M : Nat} (s : Fin N → Bool) (left right : Fin M → Fin N)
    (lp rp : Fin M → Fin 3) : Vertex N M → Fin 64 :=
  Sum.elim (fun v => sourceVertices s v.1 v.2)
    (fun e => localEdges s left right lp rp e.1 (interiorLabel e.2))

theorem witness_wheel {N M : Nat} (s : Fin N → Bool) (left right : Fin M → Fin N)
    (lp rp : Fin M → Fin 3) :
    (fun i => witness s left right lp rp∘wheelNode i)=sourceVertices s := rfl

theorem witness_edge {N M : Nat} (s : Fin N → Bool) (left right : Fin M → Fin N)
    (lp rp : Fin M → Fin 3) :
    (fun j => witness s left right lp rp∘edgeNode left right lp rp j)=localEdges s left right lp rp := by
  funext j a
  fin_cases a <;> rfl

theorem witness_score {N M : Nat} (s : Fin N → Bool) (left right : Fin M → Fin N)
    (lp rp : Fin M → Fin 3) (C : Int) (hi : ∀ j,¬(s (left j)=true ∧ s (right j)=true)) :
    score (compile left right lp rp C) (witness s left right lp rp)=
      C*(3*(N : Int)+16*(M : Int))+(∑ i : Fin N,if s i then (1 : Int) else 0) := by
  rw [compile_score,witness_wheel,witness_edge]
  have hv (i : Fin N) : vertexBase (sourceVertices s i)=3 := by
    simp only [sourceVertices,wheelColors64,vertexBase,eqWeight,Function.comp_apply,color64_eq]
    exact wheel_base (s i)
  have he (j : Fin M) : edgeScore (localEdges s left right lp rp j)=16 := local_edge_score _ _ _ _ _ j (hi j)
  have hs (i : Fin N) : eqWeight (sourceVertices s i 0) (sourceVertices s i 1)=
      if s i then (1 : Int) else 0 := by
    simp only [sourceVertices,wheelColors64,eqWeight,Function.comp_apply,color64_eq]
    exact wheel_bonus (s i)
  simp only [globalScore,globalBase,globalBonus,hv,he,hs,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  ring

theorem compiled_independent {N M : Nat} {α : Type*} [DecidableEq α]
    (left right : Fin M → Fin N) (lp rp : Fin M → Fin 3) (c : Vertex N M → α)
    (hb : globalBase (fun i => c∘wheelNode i) (fun j => c∘edgeNode left right lp rp j)=
      3*(N : Int)+16*(M : Int)) :
    ∀ j,¬(c (wheelNode (left j) 0)=c (wheelNode (left j) 1) ∧
      c (wheelNode (right j) 0)=c (wheelNode (right j) 1)) := by
  obtain ⟨hv,he⟩ := global_max_local (fun i => c∘wheelNode i) (fun j => c∘edgeNode left right lp rp j) hb
  intro j h
  apply edge_obstruction (c∘edgeNode left right lp rp j) (he j)
  have hw := compile_wiring left right lp rp c j
  constructor
  · change c (edgeNode left right lp rp j 0)=c (edgeNode left right lp rp j 1)
    rw [hw.1,hw.2.1]
    exact (selected_corner _ (hv (left j)) h.1 _).trans (selected_corner _ (hv (left j)) h.1 _).symm
  · change c (edgeNode left right lp rp j 6)=c (edgeNode left right lp rp j 7)
    rw [hw.2.2.1,hw.2.2.2]
    exact (selected_corner _ (hv (right j)) h.2 _).trans (selected_corner _ (hv (right j)) h.2 _).symm

theorem threshold_equivalence {N M : Nat} (left right : Fin M → Fin N)
    (lp rp : Fin M → Fin 3) (C K : Int) (hC : (N : Int)<C) (hK : 0≤K) :
    (∃ c : Vertex N M → Fin 64,
      C*(3*(N : Int)+16*(M : Int))+K≤score (compile left right lp rp C) c) ↔
    (∃ s : Fin N → Bool,
      (∀ j,¬(s (left j)=true ∧ s (right j)=true)) ∧
      K≤∑ i : Fin N,if s i then (1 : Int) else 0) := by
  constructor
  · rintro ⟨c,hc⟩
    let v := fun i => c∘wheelNode i
    let e := fun j => c∘edgeNode left right lp rp j
    have hc' : C*(3*(N : Int)+16*(M : Int))+K≤globalScore v e C := by
      simpa only [compile_score] using hc
    have hC0 : 0<C := lt_of_le_of_lt (Int.natCast_nonneg N) hC
    have hb : globalBase v e=3*(N : Int)+16*(M : Int) := by
      apply global_high_base v e C hC0
      linarith
    let s : Fin N → Bool := fun i => decide (c (wheelNode i 0)=c (wheelNode i 1))
    refine ⟨s,?_,?_⟩
    · intro j
      simpa [s] using compiled_independent left right lp rp c hb j
    · have hbonus : globalBonus v=∑ i : Fin N,if s i then (1 : Int) else 0 := by
        simp [globalBonus,v,s,eqWeight,Function.comp_def]
      unfold globalScore at hc'
      rw [hb,hbonus] at hc'
      linarith
  · rintro ⟨s,hs,hk⟩
    refine ⟨witness s left right lp rp,?_⟩
    rw [witness_score s left right lp rp C hs]
    linarith


#print axioms compile_score
#print axioms witness_score
#print axioms compiled_independent
#print axioms threshold_equivalence
end CoalitionOrientedGraphCompiler
