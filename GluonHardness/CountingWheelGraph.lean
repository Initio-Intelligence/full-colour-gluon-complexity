import GluonHardness.CountingWheelLocal
import GluonHardness.CoalitionRibbonCertificates
import GluonHardness.SubdivisionGraphRibbon
import GluonHardness.ClassedWeightEvaluation

/-! Literal 55-edge counting wheel and a kernel-checked genus-zero ribbon.
All three port sides lie on the triangular outer face. Parallel edges are
individual graph edges, so only the existing seven weight classes are needed. -/
noncomputable section
namespace CountingWheelGraph
open Color.MedialNetwork Color.RibbonEuler CoalitionRibbonCertificates
open CombinatorialMap.EdgeInsertion SubdivisionInterpolation
open CoalitionLocalGadget
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def leftTable : Fin 55 → Fin 7 := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,2,2,2,2,3,3,3,3,4,4,4,4,5,5,5,5,6,6,6,6,0,0,0,1,3,5,0]
def rightTable : Fin 55 → Fin 7 := ![1,1,1,1,2,2,2,2,3,3,3,3,4,4,4,4,5,5,5,5,6,6,6,6,2,2,2,2,3,3,3,3,4,4,4,4,5,5,5,5,6,6,6,6,1,1,1,1,1,1,1,3,5,1,1]
def classes : Fin 55 → Fin 7 := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,0,0,6,6,6,1]
def graph : EdgeList 7 55 := ⟨leftTable,rightTable⟩
def weights (C : Int) : Fin 7 → Int := ![C,1,-3*C,2*C,-2*C,-8*C,-C]

theorem score_eq (c : VertexColors 7) (C : Int) :
    ClassedWeightEvaluation.weightedScore graph classes (weights C) c =
      C * CountingWheelLocal.score c + eqWeight (c 0) (c 1) := by
  have hi (a b : Fin 64) (w : Int) : (if a=b then w else 0) = w*eqWeight a b := by
    unfold eqWeight
    split_ifs <;> simp
  simp only [ClassedWeightEvaluation.weightedScore,hi]
  simp [graph,leftTable,rightTable,classes,weights,Fin.sum_univ_succ,
    CountingWheelLocal.score,CountingWheelLocal.triangle,vertexBase,ringLabel,ringNext]
  ring

def nextTable : Fin 110 → Fin 110 := ![2,89,4,1,6,3,96,5,10,55,12,9,14,11,16,13,18,63,20,17,22,19,24,21,26,71,28,25,30,27,32,29,34,79,36,33,38,35,40,37,42,87,44,41,46,43,0,45,50,56,52,49,54,51,109,53,58,103,60,57,62,59,15,61,66,72,68,65,70,67,23,69,74,105,76,73,78,75,31,77,82,94,84,81,86,83,39,85,47,91,88,93,90,95,92,107,98,7,100,97,108,99,48,104,64,106,80,102,8,101]
def prevTable : Fin 110 → Fin 110 := ![46,3,0,5,2,7,4,97,108,11,8,13,10,15,12,62,14,19,16,21,18,23,20,70,22,27,24,29,26,31,28,78,30,35,32,37,34,39,36,86,38,43,40,45,42,47,44,88,102,51,48,53,50,55,52,9,49,59,56,61,58,63,60,17,104,67,64,69,66,71,68,25,65,75,72,77,74,79,76,33,106,83,80,85,82,87,84,41,90,1,92,89,94,91,81,93,6,99,96,101,98,109,107,57,103,73,105,95,100,54]
def rotation : Equiv.Perm (Dart 55) := tablePermutation nextTable prevTable
  (by decide +kernel) (by decide +kernel)
def vertexLabel (d : Dart 55) : Fin 7 := ![0,1,0,1,0,1,0,1,0,2,0,2,0,2,0,2,0,3,0,3,0,3,0,3,0,4,0,4,0,4,0,4,0,5,0,5,0,5,0,5,0,6,0,6,0,6,0,6,1,2,1,2,1,2,1,2,2,3,2,3,2,3,2,3,3,4,3,4,3,4,3,4,4,5,4,5,4,5,4,5,5,6,5,6,5,6,5,6,6,1,6,1,6,1,6,1,0,1,0,1,0,1,1,3,3,5,5,1,0,1] (finProdFinEquiv d)
def vertexRep (i : Fin 7) : Dart 55 := finProdFinEquiv.symm (![32,89,15,104,72,106,87] i)
def vertexDistance (d : Dart 55) : Nat := ![8,17,9,16,10,15,11,14,16,3,17,2,18,1,19,0,20,8,21,7,22,6,23,5,24,7,25,6,26,5,27,4,0,8,1,7,2,6,3,5,4,11,5,10,6,9,7,8,6,7,7,6,8,5,9,4,8,12,9,11,10,10,11,9,1,11,2,10,3,9,4,8,0,12,1,11,2,10,3,9,1,3,2,2,3,1,4,0,7,0,6,1,5,2,4,3,12,13,13,12,14,11,5,13,0,13,0,4,15,10] (finProdFinEquiv d)
def faceLabel (d : Dart 55) : Fin 50 := ![0,1,2,0,3,2,4,3,5,6,7,5,8,7,9,8,10,9,11,10,12,11,13,12,14,13,15,14,16,15,17,16,18,17,19,18,20,19,21,20,22,21,23,22,24,23,1,24,25,26,27,25,28,27,6,28,29,26,30,29,31,30,9,31,32,33,34,32,35,34,13,35,36,33,37,36,38,37,17,38,39,40,41,39,42,41,21,42,1,43,43,44,44,45,45,40,46,4,47,46,48,47,26,49,33,49,40,49,6,48] (finProdFinEquiv d)
def faceRep (i : Fin 50) : Dart 55 := finProdFinEquiv.symm (![0,1,2,4,6,8,9,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,48,49,50,52,56,58,60,64,65,66,68,72,74,76,80,81,82,84,89,91,93,96,98,100,103] i)
def faceDistance (d : Dart 55) : Nat := ![0,0,0,1,0,1,0,1,0,0,0,1,0,1,0,1,0,2,0,1,0,1,0,1,0,2,0,1,0,1,0,1,0,2,0,1,0,1,0,1,0,2,0,1,0,1,1,1,0,0,0,1,0,1,2,1,0,2,0,1,0,1,1,1,0,0,0,1,0,1,1,1,0,2,0,1,0,1,1,1,0,0,0,1,0,1,1,1,2,0,1,0,1,0,1,2,0,1,0,1,0,1,1,0,1,2,1,1,1,1] (finProdFinEquiv d)
def parent (d : Dart 55) : Dart 55 := finProdFinEquiv.symm (![0,0,0,2,2,4,4,6,108,8,8,10,10,12,12,14,14,16,16,18,18,20,24,22,26,24,28,26,30,28,32,30,34,32,36,34,38,36,40,38,42,40,44,42,46,44,0,46,102,48,48,50,54,55,109,9,49,103,56,57,58,59,15,61,104,64,64,66,66,68,68,25,73,105,75,73,78,79,31,33,81,94,84,85,86,87,39,41,47,1,88,89,90,91,92,93,6,96,96,98,98,100,107,102,103,106,107,95,100,108] (finProdFinEquiv d))
def distance (d : Dart 55) : Nat := ![0,1,1,2,2,3,3,4,8,9,9,10,10,11,11,12,12,13,13,14,14,15,13,14,12,13,11,12,10,11,9,10,8,9,7,8,6,7,5,6,4,5,3,4,2,3,1,2,8,9,9,10,10,11,9,10,10,9,11,10,12,11,13,12,10,11,11,12,12,13,13,14,10,9,11,10,12,11,11,10,8,7,9,8,8,7,7,6,3,2,4,3,5,4,6,5,4,5,5,6,6,7,7,8,9,8,7,6,7,8] (finProdFinEquiv d)

theorem vertex_cycles : vertexCycleCount rotation = 7 :=
  orbit_count rotation vertexLabel vertexRep vertexDistance
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem face_cycles : boundaryCycleCount rotation (selected Finset.univ) = 50 :=
  orbit_count (boundaryPermutation rotation (selected Finset.univ)) faceLabel faceRep faceDistance
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem connected : componentCount rotation Finset.univ = 1 :=
  component_count_one rotation (0,0) parent distance
    (by decide +kernel) (by decide +kernel)

theorem genus_zero : (vertexCycleCount rotation : Int)-55+
    boundaryCycleCount rotation (selected Finset.univ)=2*componentCount rotation Finset.univ := by
  rw [vertex_cycles,face_cycles,connected]
  norm_num

theorem rotation_vertex_iff (d e : Dart 55) :
    rotation.SameCycle d e ↔ vertexLabel d=vertexLabel e :=
  sameCycle_iff_label rotation vertexLabel vertexRep vertexDistance
    (by decide +kernel) (by decide +kernel) (by decide +kernel) d e

def ribbon : VariableSubdivision.GraphRibbon graph where
  rotation := rotation
  label := vertexLabel
  surjective := by
    intro i
    exact ⟨vertexRep i, (show ∀j,vertexLabel (vertexRep j)=j by decide +kernel) i⟩
  sameCycle := rotation_vertex_iff
  left := by decide +kernel
  right := by decide +kernel
  euler := genus_zero

def outerWalk (i : Fin 3) : Dart 55 := finProdFinEquiv.symm (![103,107,105] i)
def outerNext (i : Fin 3) : Fin 3 := ⟨(i.val+1)%3,Nat.mod_lt _ (by decide)⟩
theorem outer_walk : ∀i,boundaryPermutation rotation (selected Finset.univ) (outerWalk i)=
    outerWalk (outerNext i) := by decide +kernel
theorem outer_vertices : ∀i,vertexLabel (outerWalk i)=![3,1,5] i := by decide +kernel
theorem outer_injective : Function.Injective outerWalk := by decide +kernel

theorem outer_face (d : Dart 55) :
    (boundaryPermutation rotation (selected Finset.univ)).SameCycle (outerWalk 0) d ↔
      ∃i : Fin 3,outerWalk i=d := by
  rw [sameCycle_iff_label (boundaryPermutation rotation (selected Finset.univ))
    faceLabel faceRep faceDistance (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  exact (show ∀d : Dart 55,faceLabel (outerWalk 0)=faceLabel d ↔
    ∃i : Fin 3,outerWalk i=d by decide +kernel) d

#print axioms score_eq
#print axioms ribbon
#print axioms outer_face
end CountingWheelGraph
