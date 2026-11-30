import GluonHardness.CountingColorMixerLocal
import GluonHardness.CoalitionRibbonCertificates
import GluonHardness.SubdivisionGraphRibbon
import GluonHardness.ClassedWeightEvaluation

/-! Literal eight-edge NOT tile with actual endpoint and outer-face certificates. -/
noncomputable section
namespace CountingColorMixerGraph
open Color.MedialNetwork Color.RibbonEuler CoalitionRibbonCertificates
open CombinatorialMap.EdgeInsertion SubdivisionInterpolation
open scoped BigOperators
set_option maxHeartbeats 1000000
def leftTable : Fin 8 → Fin 5 := ![0,0,0,0,1,2,3,4]
def rightTable : Fin 8 → Fin 5 := ![1,2,3,4,2,3,4,1]
def graph : EdgeList 5 8 := ⟨leftTable,rightTable⟩
def classes : Fin 8 → Fin 7 := ![0,0,0,0,2,2,2,2]
def weights (C : Int) : Fin 7 → Int := ![C,1,-3*C,2*C,-2*C,-8*C,-C]
theorem score_eq (c : VertexColors 5) (C : Int) :
    ClassedWeightEvaluation.weightedScore graph classes (weights C) c =
      C*CountingColorMixerLocal.score (c 0) ![c 1,c 2,c 3,c 4] := by
  have hi (a b : Fin 64) (w : Int) : (if a=b then w else 0)=w*CountingColorMixerLocal.eqWeight a b := by
    unfold CountingColorMixerLocal.eqWeight
    split_ifs <;> simp
  simp only [ClassedWeightEvaluation.weightedScore,hi]
  simp only [graph,leftTable,rightTable,classes,weights,CountingColorMixerLocal.score,Fin.sum_univ_succ]
  simp [CountingColorMixerLocal.next]
  ring
def nextTable : Fin 16 → Fin 16 := ![6,8,0,10,2,12,4,14,15,3,9,5,11,7,13,1]
def prevTable : Fin 16 → Fin 16 := ![2,15,4,9,6,11,0,13,1,10,3,12,5,14,7,8]
def rotation : Equiv.Perm (Dart 8) := tablePermutation nextTable prevTable (by decide +kernel) (by decide +kernel)
def vertexLabel (d : Dart 8) : Fin 5 := ![0,1,0,2,0,3,0,4,1,2,2,3,3,4,4,1] (finProdFinEquiv d)
def vertexDistance (d : Dart 8) : Nat := ![0,0,3,0,2,0,1,0,1,2,1,2,1,2,1,2] (finProdFinEquiv d)
def faceLabel (d : Dart 8) : Fin 5 := ![0,1,1,2,2,3,3,0,4,1,4,2,4,3,4,0] (finProdFinEquiv d)
def faceDistance (d : Dart 8) : Nat := ![0,0,1,0,1,0,1,2,0,2,1,2,2,2,3,1] (finProdFinEquiv d)
def distance (d : Dart 8) : Nat := ![0,1,1,2,2,3,1,2,2,3,3,4,4,3,3,2] (finProdFinEquiv d)
def vertexRep (i : Fin 5) : Dart 8 := finProdFinEquiv.symm (![0,1,3,5,7] i)
def faceRep (i : Fin 5) : Dart 8 := finProdFinEquiv.symm (![0,1,3,5,8] i)
def parent (d : Dart 8) : Dart 8 := finProdFinEquiv.symm (![0,0,0,2,6,4,0,6,1,3,3,5,5,7,7,1] (finProdFinEquiv d))
theorem vertex_cycles : vertexCycleCount rotation=5 :=
  orbit_count rotation vertexLabel vertexRep vertexDistance (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem face_cycles : boundaryCycleCount rotation (selected Finset.univ)=5 :=
  orbit_count (boundaryPermutation rotation (selected Finset.univ)) faceLabel faceRep faceDistance
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem connected : componentCount rotation Finset.univ=1 :=
  component_count_one rotation (0,0) parent distance (by decide +kernel) (by decide +kernel)
theorem genus_zero : (vertexCycleCount rotation : Int)-8+boundaryCycleCount rotation (selected Finset.univ)=
    2*componentCount rotation Finset.univ := by rw [vertex_cycles,face_cycles,connected]; norm_num
theorem rotation_vertex_iff (d e : Dart 8) : rotation.SameCycle d e ↔ vertexLabel d=vertexLabel e :=
  sameCycle_iff_label rotation vertexLabel vertexRep vertexDistance
    (by decide +kernel) (by decide +kernel) (by decide +kernel) d e
def ribbon : VariableSubdivision.GraphRibbon graph where
  rotation := rotation
  label := vertexLabel
  surjective := by
    intro i
    exact ⟨vertexRep i,(show ∀i,vertexLabel (vertexRep i)=i by decide +kernel) i⟩
  sameCycle := rotation_vertex_iff
  left := by decide +kernel
  right := by decide +kernel
  euler := genus_zero

def outerWalk (i : Fin 3) : Dart 8 := finProdFinEquiv.symm (![1,2,9] i)
def outerNext (i : Fin 3) : Fin 3 := ⟨(i.val+1)%3,by omega⟩
theorem outer_walk : ∀i,boundaryPermutation rotation (selected Finset.univ) (outerWalk i)=
    outerWalk (outerNext i) := by decide +kernel
theorem outer_vertices : ∀i,vertexLabel (outerWalk i)=![1,0,2] i := by decide +kernel
theorem outer_injective : Function.Injective outerWalk := by decide +kernel
theorem outer_face (d : Dart 8) :
    (boundaryPermutation rotation (selected Finset.univ)).SameCycle (outerWalk 0) d ↔
      ∃i : Fin 3,outerWalk i=d := by
  rw [sameCycle_iff_label (boundaryPermutation rotation (selected Finset.univ))
    faceLabel faceRep faceDistance (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  exact (show ∀d : Dart 8,faceLabel (outerWalk 0)=faceLabel d ↔∃i : Fin 3,outerWalk i=d by decide +kernel) d

#print axioms score_eq
#print axioms ribbon
#print axioms outer_face
end CountingColorMixerGraph
