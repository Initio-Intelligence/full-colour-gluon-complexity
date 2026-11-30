import GluonHardness.EncodedCoalitionInputSemantics
import GluonHardness.CoalitionWeightClasses

namespace SourceCountingReduction.EncodedCoalitionGraphSemantics
open CoalitionRibbonSplice CoalitionGraphCompiler CoalitionLocalGadget
open EncodedCoalitionInputSemantics
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

def vertexCode {N M : Nat} : Vertex N M → Nat
  | .inl (v,i) => v.val*7+i.val
  | .inr (e,i) => N*7+e.val*10+i.val

def encodeEdge {N M : Nat} (C : Int) (e : WeightedEdge (Vertex N M)) : EncodedCoalition.Edge :=
  ((vertexCode e.1,vertexCode e.2.1),(CoalitionWeightClasses.classify C e.2.2).val)

theorem vertexCode_eq {N M : Nat} (v : Vertex N M) :
    vertexCode v=(CoalitionWeightClasses.vertexEquiv N M v).val := by
  rcases v with ⟨v,i⟩ | ⟨e,i⟩ <;>
    simp [vertexCode,CoalitionWeightClasses.vertexEquiv,finProdFinEquiv,finSumFinEquiv] <;> omega

theorem classify_weights (C : Int) (hC : 1<C) (i : Fin 7) :
    CoalitionWeightClasses.classify C (CoalitionWeightClasses.weights C i)=i := by
  fin_cases i <;> norm_num [CoalitionWeightClasses.weights] <;>
    unfold CoalitionWeightClasses.classify <;> split_ifs <;> norm_num at * <;> omega

theorem edgeNodes_get {N M : Nat} (ι : Incidence N M) (j : Fin M) (i : Fin 14) :
    (EncodedCoalition.edgeNodes (input ι) j.val).getD i.val 0=
      vertexCode (CoalitionOrientedGraphCompiler.edgeNode (left ι) (right ι) (leftPort ι) (rightPort ι) j i) := by
  have h0 := input_get ι (j,0)
  have h1 := input_get ι (j,1)
  simp only [Fin.val_zero,Nat.add_zero,Fin.val_one] at h0 h1
  unfold EncodedCoalition.edgeNodes
  rw [h0,h1]
  fin_cases i <;>
    simp [vertexCode,CoalitionOrientedGraphCompiler.edgeNode,wheelNode,left,right,leftPort,rightPort,
      corner,nextCorner,EncodedCoalition.corner,input]

theorem map_range {α : Type} (n : Nat) (F : Nat → α) :
    (List.range n).map F=List.ofFn (fun i : Fin n => F i.val) := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp

theorem wheel_eq {N M : Nat} (C : Int) (hC : 1<C) (v : Fin N) :
    EncodedCoalition.wheel v.val=((wheelEdges C).map (mapEdge (wheelNode (M:=M) v) 1)).map (encodeEdge C) := by
  have h0 := classify_weights C hC 0
  have h1 := classify_weights C hC 1
  have h2 := classify_weights C hC 2
  norm_num [CoalitionWeightClasses.weights] at h0 h1 h2
  simp only [EncodedCoalition.wheel,map_range,wheelEdges,List.map_append,List.map_ofFn,
    List.map_cons,List.map_nil,Function.comp_def]
  simp [encodeEdge,mapEdge,wheelNode,vertexCode,ringLabel,ringNext,h0,h1,h2]

theorem chain_eq (C : Int) (hC : 1<C) :
    EncodedCoalition.chain=chainEdges.map (fun e =>
      ((e.1.val,e.2.1.val),(CoalitionWeightClasses.classify C (C*e.2.2)).val)) := by
  have h3 := classify_weights C hC 3
  have h4 := classify_weights C hC 4
  have h5 := classify_weights C hC 5
  have h6 := classify_weights C hC 6
  norm_num [CoalitionWeightClasses.weights] at h3 h4 h5 h6
  rw [mul_comm 2 C] at h3 h4
  rw [mul_comm 8 C] at h5
  simp [EncodedCoalition.chain,EncodedCoalition.piece,EncodedCoalition.alpha,EncodedCoalition.beta,
    chainEdges,alphaEdges,betaEdges,mapEdge,leftPiece,middlePiece,rightPiece,h3,h4,h5,h6]

theorem piece_edgeNodes_eq {N M : Nat} (ι : Incidence N M) (C : Int) (hC : 1<C) (j : Fin M) :
    EncodedCoalition.piece (EncodedCoalition.edgeNodes (input ι) j.val) EncodedCoalition.chain=
      (chainEdges.map (mapEdge (CoalitionOrientedGraphCompiler.edgeNode
        (left ι) (right ι) (leftPort ι) (rightPort ι) j) C)).map (encodeEdge C) := by
  rw [chain_eq C hC]
  simp only [EncodedCoalition.piece,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro e _
  simp only [edgeNodes_get,encodeEdge,mapEdge]

 theorem edges_eq {N M : Nat} (ι : Incidence N M) (C : Int) (hC : 1<C) :
    EncodedCoalition.edges (input ι)=
      (CoalitionOrientedGraphCompiler.compile (left ι) (right ι) (leftPort ι) (rightPort ι) C).map (encodeEdge C) := by
  simp only [EncodedCoalition.edges,input,CoalitionOrientedGraphCompiler.compile,List.map_append,List.map_flatten,
    List.map_map,List.map_ofFn,Function.comp_def,map_range]
  congr 1
  · apply congrArg List.flatten
    apply congrArg List.ofFn
    funext v
    exact wheel_eq C hC v
  · apply congrArg List.flatten
    apply congrArg List.ofFn
    funext j
    exact piece_edgeNodes_eq ι C hC j

theorem graph_edges_eq {N M : Nat} (ι : Incidence N M) (C : Int) (hC : 1<C) :
    (EncodedCoalition.edges (input ι)).map Prod.fst = List.ofFn (fun i =>
      (((CoalitionWeightClasses.graph (left ι) (right ι) (leftPort ι) (rightPort ι) C).left i).val,
       ((CoalitionWeightClasses.graph (left ι) (right ι) (leftPort ι) (rightPort ι) C).right i).val)) := by
  rw [edges_eq ι C hC]
  simp only [List.map_map, Function.comp_def, encodeEdge, vertexCode_eq, CoalitionWeightClasses.graph]
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp

theorem graph_classes_eq {N M : Nat} (ι : Incidence N M) (C : Int) (hC : 1<C) :
    (EncodedCoalition.edges (input ι)).map Prod.snd = List.ofFn (fun i =>
      (CoalitionWeightClasses.classes (left ι) (right ι) (leftPort ι) (rightPort ι) C i).val) := by
  rw [edges_eq ι C hC]
  simp only [List.map_map, Function.comp_def, encodeEdge, CoalitionWeightClasses.classes]
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp

#print axioms graph_edges_eq
#print axioms graph_classes_eq
#print axioms vertexCode_eq
#print axioms classify_weights
#print axioms edgeNodes_get
#print axioms wheel_eq
#print axioms chain_eq
#print axioms piece_edgeNodes_eq
#print axioms edges_eq
end SourceCountingReduction.EncodedCoalitionGraphSemantics
