import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import GluonHardness.CoalitionIndependentExtraction

/-! Explicit finite weighted edge-list substitution. Parallel edges remain
separate summands. No embedding or global planarity assertion is made. -/
namespace CoalitionGraphCompiler
open CoalitionLocalGadget
open scoped BigOperators

abbrev WeightedEdge (V : Type*) := V × V × Int

def score {V α : Type*} [DecidableEq α] (edges : List (WeightedEdge V)) (c : V → α) : Int :=
  (edges.map (fun e => e.2.2 * eqWeight (c e.1) (c e.2.1))).sum

def mapEdge {V W : Type*} (f : V → W) (C : Int) (e : WeightedEdge V) : WeightedEdge W :=
  (f e.1,f e.2.1,C*e.2.2)

theorem score_append {V α : Type*} [DecidableEq α]
    (xs ys : List (WeightedEdge V)) (c : V → α) :
    score (xs++ys) c=score xs c+score ys c := by simp [score]

theorem score_map {V W α : Type*} [DecidableEq α]
    (xs : List (WeightedEdge V)) (f : V → W) (C : Int) (c : W → α) :
    score (xs.map (mapEdge f C)) c=C*score xs (c∘f) := by
  induction xs with
  | nil => simp [score]
  | cons e xs ih =>
    simp only [List.map_cons,score,List.map_cons,List.sum_cons,mapEdge,Function.comp_apply] at ih ⊢
    rw [ih]
    ring

def alphaEdges : List (WeightedEdge (Fin 6)) :=
  [(0,1,2),(1,2,2),(2,3,2),(3,0,2),(3,4,2),(4,5,2),
    (0,2,-2),(1,3,-2),(3,5,-2),(0,4,-8),(1,5,-8)]
def betaEdges : List (WeightedEdge (Fin 6)) := alphaEdges++[(0,1,-1),(4,5,-1)]

theorem alpha_score {α : Type*} [DecidableEq α] (c : Fin 6 → α) : score alphaEdges c=alpha c := by
  simp only [score,alphaEdges,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,alpha,same,eqWeight]
  ring

theorem beta_score {α : Type*} [DecidableEq α] (c : Fin 6 → α) : score betaEdges c=beta c := by
  rw [betaEdges,score_append,alpha_score]
  simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,beta,same,eqWeight]
  ring

def leftPiece : Fin 6 → Fin 14 := ![0,1,8,9,2,3]
def middlePiece : Fin 6 → Fin 14 := ![2,3,10,11,4,5]
def rightPiece : Fin 6 → Fin 14 := ![4,5,12,13,6,7]
def chainEdges : List (WeightedEdge (Fin 14)) :=
  betaEdges.map (mapEdge leftPiece 1)++alphaEdges.map (mapEdge middlePiece 1)++
    betaEdges.map (mapEdge rightPiece 1)

theorem chain_score {α : Type*} [DecidableEq α] (c : Fin 14 → α) :
    score chainEdges c=edgeScore c := by
  simp only [chainEdges,score_append,score_map,one_mul,beta_score,alpha_score]
  have hl : c∘leftPiece=![c 0,c 1,c 8,c 9,c 2,c 3] := by funext i; fin_cases i <;> rfl
  have hm : c∘middlePiece=![c 2,c 3,c 10,c 11,c 4,c 5] := by funext i; fin_cases i <;> rfl
  have hr : c∘rightPiece=![c 4,c 5,c 12,c 13,c 6,c 7] := by funext i; fin_cases i <;> rfl
  rw [hl,hm,hr]
  rfl

def wheelEdges (C : Int) : List (WeightedEdge (Fin 7)) :=
  List.ofFn (fun i : Fin 6 => (0,ringLabel i,C))++
  List.ofFn (fun i : Fin 6 => (ringLabel i,ringLabel (ringNext i),-3*C))++[(0,1,1)]

theorem wheel_score {α : Type*} [DecidableEq α] (c : Fin 7 → α) (C : Int) :
    score (wheelEdges C) c=vertexScore c C := by
  simp only [wheelEdges,score,List.map_append,List.sum_append,List.map_ofFn,List.sum_ofFn,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Function.comp_apply,one_mul,add_zero]
  simp only [← Finset.mul_sum,vertexScore,vertexBase]
  ring

abbrev Vertex (N M : Nat) := (Fin N × Fin 7) ⊕ (Fin M × Fin 10)
def wheelNode {N M : Nat} (i : Fin N) (a : Fin 7) : Vertex N M := .inl (i,a)

def edgeNode {N M : Nat} (left right : Fin M → Fin N) (lp rp : Fin M → Fin 3)
    (j : Fin M) : Fin 14 → Vertex N M :=
  ![wheelNode (left j) (corner (lp j)),wheelNode (left j) (corner (nextCorner (lp j))),
    .inr (j,0),.inr (j,1),.inr (j,2),.inr (j,3),
    wheelNode (right j) (corner (rp j)),wheelNode (right j) (corner (nextCorner (rp j))),
    .inr (j,4),.inr (j,5),.inr (j,6),.inr (j,7),.inr (j,8),.inr (j,9)]

def compile {N M : Nat} (left right : Fin M → Fin N) (lp rp : Fin M → Fin 3) (C : Int) :
    List (WeightedEdge (Vertex N M)) :=
  (List.ofFn (fun i : Fin N => (wheelEdges C).map (mapEdge (wheelNode i) 1))).flatten++
  (List.ofFn (fun j : Fin M => chainEdges.map (mapEdge (edgeNode left right lp rp j) C))).flatten

theorem score_flatten {V α : Type*} [DecidableEq α]
    (xs : List (List (WeightedEdge V))) (c : V → α) :
    score xs.flatten c=(xs.map (fun es => score es c)).sum := by
  induction xs with
  | nil => simp [score]
  | cons es xs ih => simp [List.flatten_cons,score_append,ih]

theorem compile_score {N M : Nat} {α : Type*} [DecidableEq α]
    (left right : Fin M → Fin N) (lp rp : Fin M → Fin 3) (C : Int) (c : Vertex N M → α) :
    score (compile left right lp rp C) c=
      globalScore (fun i => c∘wheelNode i) (fun j => c∘edgeNode left right lp rp j) C := by
  simp only [compile,score_append,score_flatten,List.map_ofFn,List.sum_ofFn,Function.comp_apply,
    score_map,one_mul,wheel_score,chain_score]
  simp only [globalScore,globalBase,globalBonus,vertexScore,Finset.sum_add_distrib,← Finset.mul_sum]
  ring

theorem compile_wiring {N M : Nat} {α : Type*}
    (left right : Fin M → Fin N) (lp rp : Fin M → Fin 3) (c : Vertex N M → α) (j : Fin M) :
    c (edgeNode left right lp rp j 0)=c (wheelNode (left j) (corner (lp j))) ∧
    c (edgeNode left right lp rp j 1)=c (wheelNode (left j) (corner (nextCorner (lp j)))) ∧
    c (edgeNode left right lp rp j 6)=c (wheelNode (right j) (corner (rp j))) ∧
    c (edgeNode left right lp rp j 7)=c (wheelNode (right j) (corner (nextCorner (rp j)))) := by
  simp [edgeNode]

theorem vertex_count (N M : Nat) : Fintype.card (Vertex N M)=7*N+10*M := by
  simp [Vertex]; omega

theorem edge_count {N M : Nat} (left right : Fin M → Fin N) (lp rp : Fin M → Fin 3) (C : Int) :
    (compile left right lp rp C).length=13*N+37*M := by
  simp [compile,wheelEdges,chainEdges,betaEdges,alphaEdges,List.length_flatten,List.map_ofFn,List.sum_ofFn]
  omega

def interiorLabel : Fin 10 → Fin 14 := ![2,3,4,5,8,9,10,11,12,13]

def witness {N M : Nat} (s : Fin N → Bool) (left right : Fin M → Fin N)
    (lp rp : Fin M → Fin 3) : Vertex N M → Fin 64 :=
  Sum.elim (fun v => sourceVertices s v.1 v.2)
    (fun e => sourceEdges s left right lp rp e.1 (interiorLabel e.2))

theorem witness_wheel {N M : Nat} (s : Fin N → Bool) (left right : Fin M → Fin N)
    (lp rp : Fin M → Fin 3) :
    (fun i => witness s left right lp rp∘wheelNode i)=sourceVertices s := rfl

theorem witness_edge {N M : Nat} (s : Fin N → Bool) (left right : Fin M → Fin N)
    (lp rp : Fin M → Fin 3) :
    (fun j => witness s left right lp rp∘edgeNode left right lp rp j)=sourceEdges s left right lp rp := by
  funext j a
  fin_cases a <;> rfl

theorem witness_score {N M : Nat} (s : Fin N → Bool) (left right : Fin M → Fin N)
    (lp rp : Fin M → Fin 3) (C : Int) (hi : ∀ j,¬(s (left j)=true ∧ s (right j)=true)) :
    score (compile left right lp rp C) (witness s left right lp rp)=
      C*(3*(N : Int)+16*(M : Int))+(∑ i : Fin N,if s i then (1 : Int) else 0) := by
  rw [compile_score,witness_wheel,witness_edge]
  exact independent_witness_score s left right lp rp hi C

theorem compiled_independent {N M : Nat} {α : Type*} [DecidableEq α]
    (left right : Fin M → Fin N) (lp rp : Fin M → Fin 3) (c : Vertex N M → α)
    (hb : globalBase (fun i => c∘wheelNode i) (fun j => c∘edgeNode left right lp rp j)=
      3*(N : Int)+16*(M : Int)) :
    ∀ j,¬(c (wheelNode (left j) 0)=c (wheelNode (left j) 1) ∧
      c (wheelNode (right j) 0)=c (wheelNode (right j) 1)) := by
  apply independent_extraction (fun i => c∘wheelNode i) (fun j => c∘edgeNode left right lp rp j)
    left right lp rp
  · intro j
    exact ⟨(compile_wiring left right lp rp c j).1,(compile_wiring left right lp rp c j).2.1⟩
  · intro j
    exact (compile_wiring left right lp rp c j).2.2
  · exact hb

#print axioms witness_score
#print axioms compiled_independent

#print axioms compile_score
#print axioms compile_wiring
#print axioms vertex_count
#print axioms edge_count
end CoalitionGraphCompiler
