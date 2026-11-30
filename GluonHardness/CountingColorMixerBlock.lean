import GluonHardness.CountingColorMixerGraph

/-! A first-slot and a second-slot NOT tile, with opposite rotations, glued
along their intermediate ordered pair. Both terminal edges lie on one face. -/
noncomputable section
namespace CountingColorMixerBlock
open Color.MedialNetwork Color.RibbonEuler CoalitionRibbonCertificates
open CombinatorialMap.EdgeInsertion SubdivisionInterpolation
set_option maxHeartbeats 2000000
def leftTable : Fin 16 → Fin 8 := ![0,0,0,0,1,2,3,4,2,2,2,2,0,5,6,7]
def rightTable : Fin 16 → Fin 8 := ![1,2,3,4,2,3,4,1,0,5,6,7,5,6,7,0]
def graph : EdgeList 8 16 := ⟨leftTable,rightTable⟩
def classes : Fin 16 → Fin 7 := ![0,0,0,0,2,2,2,2,0,0,0,0,2,2,2,2]
def nextTable : Fin 32 → Fin 32 := ![6,8,17,10,2,12,4,14,15,18,9,5,11,7,13,1,3,31,20,25,22,27,16,29,0,26,19,28,21,30,23,24]
def prevTable : Fin 32 → Fin 32 := ![24,15,4,16,6,11,0,13,1,10,3,12,5,14,7,8,22,2,9,26,18,28,20,30,31,19,25,21,27,23,29,17]
def rotation : Equiv.Perm (Dart 16) := tablePermutation nextTable prevTable (by decide +kernel) (by decide +kernel)
def vertexLabel (d : Dart 16) : Fin 8 := ![0,1,0,2,0,3,0,4,1,2,2,3,3,4,4,1,2,0,2,5,2,6,2,7,0,5,5,6,6,7,7,0] (finProdFinEquiv d)
def vertexDistance (d : Dart 16) : Nat := ![0,0,3,0,2,0,1,0,1,2,1,2,1,2,1,2,6,4,3,0,4,0,5,0,6,1,2,1,2,1,2,5] (finProdFinEquiv d)
def faceLabel (d : Dart 16) : Fin 10 := ![0,1,2,3,3,4,4,0,5,1,5,3,5,4,5,0,2,6,7,1,8,7,6,8,1,9,7,9,8,9,6,9] (finProdFinEquiv d)
def faceDistance (d : Dart 16) : Nat := ![0,0,0,0,1,0,1,2,0,3,1,2,2,2,3,1,1,0,0,2,0,2,1,2,1,0,1,3,1,2,2,1] (finProdFinEquiv d)
def distance (d : Dart 16) : Nat := ![0,1,3,4,2,3,1,2,2,3,4,4,4,3,3,2,4,3,4,3,5,5,5,4,1,2,3,4,5,4,3,2] (finProdFinEquiv d)
def vertexRep (i : Fin 8) : Dart 16 := finProdFinEquiv.symm (![0,1,3,5,7,19,21,23] i)
def faceRep (i : Fin 10) : Dart 16 := finProdFinEquiv.symm (![0,1,2,3,5,8,17,18,20,25] i)
def parent (d : Dart 16) : Dart 16 := finProdFinEquiv.symm (![0,0,4,2,6,4,0,6,1,8,9,5,5,7,7,1,17,31,19,25,18,27,16,30,0,24,25,26,29,30,31,24] (finProdFinEquiv d))
theorem vertex_cycles : vertexCycleCount rotation=8 :=
  orbit_count rotation vertexLabel vertexRep vertexDistance (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem face_cycles : boundaryCycleCount rotation (selected Finset.univ)=10 :=
  orbit_count (boundaryPermutation rotation (selected Finset.univ)) faceLabel faceRep faceDistance
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem connected : componentCount rotation Finset.univ=1 :=
  component_count_one rotation (0,0) parent distance (by decide +kernel) (by decide +kernel)
theorem genus_zero : (vertexCycleCount rotation : Int)-16+boundaryCycleCount rotation (selected Finset.univ)=
    2*componentCount rotation Finset.univ := by rw [vertex_cycles,face_cycles,connected]; norm_num
theorem rotation_vertex_iff (d e : Dart 16) : rotation.SameCycle d e ↔ vertexLabel d=vertexLabel e :=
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

def input : Dart 16 := (0,1)
def output : Dart 16 := (9,1)
def outerWalk (i : Fin 4) : Dart 16 := finProdFinEquiv.symm (![1,24,19,9] i)
def outerNext (i : Fin 4) : Fin 4 := ⟨(i.val+1)%4,by omega⟩
theorem outer_walk : ∀i,boundaryPermutation rotation (selected Finset.univ) (outerWalk i)=
    outerWalk (outerNext i) := by decide +kernel
theorem outer_vertices : ∀i,vertexLabel (outerWalk i)=![1,0,5,2] i := by decide +kernel
theorem outer_injective : Function.Injective outerWalk := by decide +kernel
theorem outer_face (d : Dart 16) :
    (boundaryPermutation rotation (selected Finset.univ)).SameCycle input d ↔
      ∃i : Fin 4,outerWalk i=d := by
  rw [sameCycle_iff_label (boundaryPermutation rotation (selected Finset.univ))
    faceLabel faceRep faceDistance (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  exact (show ∀d : Dart 16,faceLabel input=faceLabel d ↔∃i : Fin 4,outerWalk i=d by decide +kernel) d
theorem terminals_same_face :
    (boundaryPermutation rotation (selected Finset.univ)).SameCycle input output :=
  (outer_face output).mpr ⟨2,rfl⟩
#print axioms ribbon
#print axioms terminals_same_face
end CountingColorMixerBlock
