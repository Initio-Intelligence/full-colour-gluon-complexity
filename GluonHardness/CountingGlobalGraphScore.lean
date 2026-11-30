import GluonHardness.CountingGlobalGraphCore
import GluonHardness.CountingColorMixerStripCountingGraph

/-! Weighted score of the literal global graph, preserving every parallel edge
and the actual shared terminal labels. No planarity premise is used here. -/
noncomputable section
namespace CountingGlobalGraphScore
open CountingGlobalGraphCore Color.MedialNetwork SubdivisionInterpolation
open CoalitionLocalGadget
open scoped BigOperators
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

abbrev Colors (N M r : Nat) := Vertex N M r → Fin 64

def wheels (c : Colors N M r) (v : Fin N) : VertexColors 7 := fun i=>c (.inl (v,i))
def chains (c : Colors N M r) (e : Fin M) : VertexColors 14 := fun i=>c (.inr (.inl (e,i)))
def strips (ι : (Fin M × Fin 2) ≃ (Fin N × Fin 3)) (r : Nat) (hr : 0<r)
    (c : Colors N M r) (d : Fin M × Fin 2) : VertexColors (CountingColorMixerStripGraph.vertexCount (2*r-1)) :=
  fun i=>c (stripLabel ι r hr d i)

def chainGraph : EdgeList 14 37 :=
  ⟨fun i=>(CoalitionRibbonTiles.Chain.endpoints i).1,fun i=>(CoalitionRibbonTiles.Chain.endpoints i).2⟩

theorem chain_score (c : VertexColors 14) (C : Int) :
    ClassedWeightEvaluation.weightedScore chainGraph chainClass (CountingWheelGraph.weights C) c=
      C*edgeScore c := by
  have hi (a b : Fin 64) (w : Int) : (if a=b then w else 0)=w*eqWeight a b := by
    unfold eqWeight
    split_ifs <;> simp
  simp only [ClassedWeightEvaluation.weightedScore,hi]
  simp [chainGraph,chainClass,CoalitionRibbonTiles.Chain.endpoints,EncodedCoalition.chain,
    EncodedCoalition.piece,EncodedCoalition.beta,EncodedCoalition.alpha,
    CoalitionGraphCompiler.chainEdges,CoalitionGraphCompiler.mapEdge,CoalitionGraphCompiler.betaEdges,
    CoalitionGraphCompiler.alphaEdges,CoalitionGraphCompiler.leftPiece,CoalitionGraphCompiler.middlePiece,
    CoalitionGraphCompiler.rightPiece,CountingWheelGraph.weights,Fin.sum_univ_succ,edgeScore,beta,alpha,same,eqWeight]
  simp only [hi]
  unfold eqWeight
  ring!

def pull (c : VertexColors (vertexCount N M r)) : Colors N M r :=
  fun v=>c (vertexEnumeration N M r v)

theorem graph_score_pieces (ι : (Fin M × Fin 2) ≃ (Fin N × Fin 3)) (r : Nat) (hr : 0<r)
    (c : VertexColors (vertexCount N M r)) (C : Int) :
    ClassedWeightEvaluation.weightedScore (graph ι r hr) (classes r) (CountingWheelGraph.weights C) c=
      (∑v,ClassedWeightEvaluation.weightedScore CountingWheelGraph.graph CountingWheelGraph.classes
        (CountingWheelGraph.weights C) (wheels (pull c) v))+
      (∑e,ClassedWeightEvaluation.weightedScore chainGraph chainClass (CountingWheelGraph.weights C)
        (chains (pull c) e))+
      ∑d : Fin M × Fin 2,ClassedWeightEvaluation.weightedScore
        (CountingColorMixerStripGraph.graph (2*r-1)) (CountingColorMixerStripGraph.classes (2*r-1))
        (CountingColorMixerGraph.weights C) (strips ι r hr (pull c) d) := by
  unfold ClassedWeightEvaluation.weightedScore
  rw [← (edgeEnumeration N M r).sum_comp]
  simp only [graph,classes,Equiv.symm_apply_apply,Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [left,right,edgeClass,wheels,chains,strips,pull,chainGraph,add_assoc]
  rfl

theorem graph_score (ι : (Fin M × Fin 2) ≃ (Fin N × Fin 3)) (r : Nat) (hr : 0<r)
    (c : VertexColors (vertexCount N M r)) (C : Int) :
    ClassedWeightEvaluation.weightedScore (graph ι r hr) (classes r) (CountingWheelGraph.weights C) c=
      C*((∑v,CountingWheelLocal.score (wheels (pull c) v))+
        (∑e,edgeScore (chains (pull c) e))+
        ∑d : Fin M × Fin 2,CountingColorMixerStripCounting.rawScore (2*r-1)
          (fun v=>strips ι r hr (pull c) d (CountingColorMixerStripGraph.vertexEnumeration (2*r-1) v)))+
      globalBonus (wheels (pull c)) := by
  rw [graph_score_pieces]
  simp_rw [CountingWheelGraph.score_eq,chain_score,CountingColorMixerStripCounting.graph_score]
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,globalBonus]
  ring!

#print axioms chain_score
#print axioms graph_score
end CountingGlobalGraphScore
