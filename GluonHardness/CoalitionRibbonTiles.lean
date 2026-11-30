import GluonHardness.CoalitionRibbonCertificates
import GluonHardness.CoalitionGraphCompiler

/-! Explicit dart rotations for the literal finite weighted gadget edge lists.
All finite table properties are checked by the Lean kernel. -/
noncomputable section
namespace CoalitionRibbonTiles
open Color.MedialNetwork Color.RibbonEuler CombinatorialMap.EdgeInsertion CoalitionRibbonCertificates
set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Alpha
def nextTable : Fin 22 → Fin 22 := ![12,20,1,4,13,15,5,18,6,10,19,17,7,3,2,16,8,21,0,9,14,11]
def prevTable : Fin 22 → Fin 22 := ![18,2,14,13,3,6,8,12,16,19,9,21,0,4,20,5,15,11,7,10,1,17]
def rotation : Equiv.Perm (Dart 11) := tablePermutation nextTable prevTable
  (by decide +kernel) (by decide +kernel)
def vertexLabel (d : Dart 11) : Fin 6 := ![0,1,1,2,2,3,3,0,3,4,4,5,0,2,1,3,3,5,0,4,1,5] (finProdFinEquiv d)
def vertexRep (i : Fin 6) : Dart 11 := finProdFinEquiv.symm (![0,1,3,5,9,11] i)
def vertexDistance (d : Dart 11) : Nat := ![0,0,3,0,1,0,4,2,3,0,1,0,1,2,2,1,2,1,3,2,1,2] (finProdFinEquiv d)
def faceLabel (d : Dart 11) : Fin 7 := ![0,1,0,2,3,2,3,4,4,5,1,5,3,0,2,6,5,6,1,4,6,1] (finProdFinEquiv d)
def faceRep (i : Fin 7) : Dart 11 := finProdFinEquiv.symm (![0,1,3,4,7,9,15] i)
def faceDistance (d : Dart 11) : Nat := ![0,0,1,0,0,2,1,0,1,0,2,2,2,2,1,0,1,2,1,2,1,3] (finProdFinEquiv d)
def parent (d : Dart 11) : Dart 11 := finProdFinEquiv.symm (![0,0,1,13,13,6,7,12,6,19,19,10,0,12,20,14,8,21,0,18,1,20] (finProdFinEquiv d))
def distance (d : Dart 11) : Nat := ![0,1,2,3,3,4,3,2,4,3,3,4,1,2,3,4,5,4,1,2,2,3] (finProdFinEquiv d)

def endpoints (i : Fin 11) : Fin 6 × Fin 6 :=
  let e := (CoalitionGraphCompiler.alphaEdges).getD i.val (0,0,0)
  (e.1,e.2.1)

theorem incidence_matches : ∀ d : Dart 11,vertexLabel d=
    if d.2=0 then (endpoints d.1).1 else (endpoints d.1).2 := by decide +kernel

theorem vertex_cycles : vertexCycleCount rotation=6 := by
  exact orbit_count rotation vertexLabel vertexRep vertexDistance
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem face_cycles : boundaryCycleCount rotation (selected Finset.univ)=7 := by
  exact orbit_count (boundaryPermutation rotation (selected Finset.univ)) faceLabel faceRep faceDistance
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem connected : componentCount rotation Finset.univ=1 := by
  exact component_count_one rotation (0,0) parent distance
    (by decide +kernel) (by decide +kernel)

theorem genus_zero : (vertexCycleCount rotation : Int)-11+
    boundaryCycleCount rotation (selected Finset.univ)=2*componentCount rotation Finset.univ := by
  rw [vertex_cycles,face_cycles,connected]
  norm_num

def outerWalk (i : Fin 4) : Dart 11 := finProdFinEquiv.symm (![1,18,10,21] i)
def outerNext (i : Fin 4) : Fin 4 := ⟨(i.val+1)%4,Nat.mod_lt _ (by decide)⟩
theorem outer_walk : ∀ i,boundaryPermutation rotation (selected Finset.univ) (outerWalk i)=
    outerWalk (outerNext i) := by decide +kernel
theorem outer_vertices : ∀ i,vertexLabel (outerWalk i)=![1,0,4,5] i := by decide +kernel

#print axioms incidence_matches
#print axioms genus_zero
#print axioms outer_walk
theorem rotation_vertex_iff (d e : Dart 11) :
    rotation.SameCycle d e ↔ vertexLabel d=vertexLabel e :=
  sameCycle_iff_label rotation vertexLabel vertexRep vertexDistance
    (by decide +kernel) (by decide +kernel) (by decide +kernel) d e

theorem outer_injective : Function.Injective outerWalk := by decide +kernel

theorem outer_face (d : Dart 11) :
    (boundaryPermutation rotation (selected Finset.univ)).SameCycle (outerWalk 0) d ↔
      ∃ i : Fin 4,outerWalk i=d := by
  rw [sameCycle_iff_label (boundaryPermutation rotation (selected Finset.univ))
    faceLabel faceRep faceDistance (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  exact (show ∀ d : Dart 11,faceLabel (outerWalk 0)=faceLabel d ↔
    ∃ i : Fin 4,outerWalk i=d by decide +kernel) d

#print axioms rotation_vertex_iff
#print axioms outer_face
end Alpha

namespace Beta
def nextTable : Fin 26 → Fin 26 := ![12,23,1,4,13,15,5,18,6,24,19,25,7,3,2,16,8,21,22,9,14,11,0,20,10,17]
def prevTable : Fin 26 → Fin 26 := ![22,2,14,13,3,6,8,12,16,19,24,21,0,4,20,5,15,25,7,10,23,17,18,1,9,11]
def rotation : Equiv.Perm (Dart 13) := tablePermutation nextTable prevTable
  (by decide +kernel) (by decide +kernel)
def vertexLabel (d : Dart 13) : Fin 6 := ![0,1,1,2,2,3,3,0,3,4,4,5,0,2,1,3,3,5,0,4,1,5,0,1,4,5] (finProdFinEquiv d)
def vertexRep (i : Fin 6) : Dart 13 := finProdFinEquiv.symm (![0,1,3,5,9,11] i)
def vertexDistance (d : Dart 13) : Nat := ![0,0,4,0,1,0,4,2,3,0,2,0,1,2,3,1,2,2,3,3,2,3,4,1,1,1] (finProdFinEquiv d)
def faceLabel (d : Dart 13) : Fin 9 := ![0,1,0,2,3,2,3,4,4,5,6,7,3,0,2,8,5,8,6,4,8,6,1,6,7,5] (finProdFinEquiv d)
def faceRep (i : Fin 9) : Dart 13 := finProdFinEquiv.symm (![0,1,3,4,7,9,10,11,15] i)
def faceDistance (d : Dart 13) : Nat := ![0,0,1,0,0,2,1,0,1,0,0,0,2,2,1,0,1,2,3,2,1,1,1,2,1,2] (finProdFinEquiv d)
def parent (d : Dart 13) : Dart 13 := finProdFinEquiv.symm (![0,0,1,13,13,6,7,12,6,19,19,10,0,12,2,14,8,21,22,18,23,20,0,22,9,24] (finProdFinEquiv d))
def distance (d : Dart 13) : Nat := ![0,1,2,3,3,4,3,2,4,4,4,5,1,2,3,4,5,5,2,3,3,4,1,2,5,6] (finProdFinEquiv d)

def endpoints (i : Fin 13) : Fin 6 × Fin 6 :=
  let e := (CoalitionGraphCompiler.betaEdges).getD i.val (0,0,0)
  (e.1,e.2.1)

theorem incidence_matches : ∀ d : Dart 13,vertexLabel d=
    if d.2=0 then (endpoints d.1).1 else (endpoints d.1).2 := by decide +kernel

theorem vertex_cycles : vertexCycleCount rotation=6 := by
  exact orbit_count rotation vertexLabel vertexRep vertexDistance
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem face_cycles : boundaryCycleCount rotation (selected Finset.univ)=9 := by
  exact orbit_count (boundaryPermutation rotation (selected Finset.univ)) faceLabel faceRep faceDistance
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem connected : componentCount rotation Finset.univ=1 := by
  exact component_count_one rotation (0,0) parent distance
    (by decide +kernel) (by decide +kernel)

theorem genus_zero : (vertexCycleCount rotation : Int)-13+
    boundaryCycleCount rotation (selected Finset.univ)=2*componentCount rotation Finset.univ := by
  rw [vertex_cycles,face_cycles,connected]
  norm_num

def outerWalk (i : Fin 4) : Dart 13 := finProdFinEquiv.symm (![10,21,23,18] i)
def outerNext (i : Fin 4) : Fin 4 := ⟨(i.val+1)%4,Nat.mod_lt _ (by decide)⟩
theorem outer_walk : ∀ i,boundaryPermutation rotation (selected Finset.univ) (outerWalk i)=
    outerWalk (outerNext i) := by decide +kernel
theorem outer_vertices : ∀ i,vertexLabel (outerWalk i)=![4,5,1,0] i := by decide +kernel

#print axioms incidence_matches
#print axioms genus_zero
#print axioms outer_walk
theorem rotation_vertex_iff (d e : Dart 13) :
    rotation.SameCycle d e ↔ vertexLabel d=vertexLabel e :=
  sameCycle_iff_label rotation vertexLabel vertexRep vertexDistance
    (by decide +kernel) (by decide +kernel) (by decide +kernel) d e

theorem outer_injective : Function.Injective outerWalk := by decide +kernel

theorem outer_face (d : Dart 13) :
    (boundaryPermutation rotation (selected Finset.univ)).SameCycle (outerWalk 0) d ↔
      ∃ i : Fin 4,outerWalk i=d := by
  rw [sameCycle_iff_label (boundaryPermutation rotation (selected Finset.univ))
    faceLabel faceRep faceDistance (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  exact (show ∀ d : Dart 13,faceLabel (outerWalk 0)=faceLabel d ↔
    ∃ i : Fin 4,outerWalk i=d by decide +kernel) d

#print axioms rotation_vertex_iff
#print axioms outer_face
end Beta

namespace Chain
def nextTable : Fin 74 → Fin 74 := ![12,23,1,4,13,15,5,18,6,24,26,25,7,3,2,16,8,21,22,9,14,46,0,20,10,17,38,11,27,30,39,41,31,44,32,36,70,43,33,29,28,42,34,47,19,35,40,68,60,71,49,52,61,63,53,66,54,72,67,73,55,51,50,64,56,69,45,57,62,59,48,37,58,65]
def prevTable : Fin 74 → Fin 74 := ![22,2,14,13,3,6,8,12,16,19,24,27,0,4,20,5,15,25,7,44,23,17,18,1,9,11,10,28,40,39,29,32,34,38,42,45,35,71,26,30,46,31,41,37,33,66,21,43,70,50,62,61,51,54,56,60,64,67,72,69,48,52,68,53,63,73,55,58,47,65,36,49,57,59]
def rotation : Equiv.Perm (Dart 37) := tablePermutation nextTable prevTable
  (by decide +kernel) (by decide +kernel)
def vertexLabel (d : Dart 37) : Fin 14 := ![0,1,1,8,8,9,9,0,9,2,2,3,0,8,1,9,9,3,0,2,1,3,0,1,2,3,2,3,3,10,10,11,11,2,11,4,4,5,2,10,3,11,11,5,2,4,3,5,4,5,5,12,12,13,13,4,13,6,6,7,4,12,5,13,13,7,4,6,5,7,4,5,6,7] (finProdFinEquiv d)
def vertexRep (i : Fin 14) : Dart 37 := finProdFinEquiv.symm (![0,1,9,11,35,37,57,59,3,5,29,31,51,53] i)
def vertexDistance (d : Dart 37) : Nat := ![0,0,4,0,1,0,4,2,3,0,2,0,1,2,3,1,2,2,3,7,2,3,4,1,1,1,3,7,6,0,1,0,4,5,3,0,1,0,4,2,5,1,2,1,6,7,4,2,3,6,5,0,1,0,4,5,3,0,2,0,4,2,4,1,2,2,6,3,3,3,2,7,1,1] (finProdFinEquiv d)
def faceLabel (d : Dart 37) : Fin 25 := ![0,1,0,2,3,2,3,4,4,5,6,7,3,0,2,8,5,8,9,4,8,9,1,9,7,5,10,6,10,11,12,11,12,13,13,14,15,14,12,10,11,16,14,16,9,13,16,9,17,18,17,19,20,19,20,21,21,22,9,23,20,17,19,24,22,24,9,21,24,9,18,15,23,22] (finProdFinEquiv d)
def faceRep (i : Fin 25) : Dart 37 := finProdFinEquiv.symm (![0,1,3,4,7,9,10,11,15,18,26,29,30,33,35,36,41,48,49,51,52,55,57,59,63] i)
def faceDistance (d : Dart 37) : Nat := ![0,0,1,0,0,2,1,0,1,0,0,0,2,2,1,0,1,2,0,2,1,6,1,7,1,2,0,1,1,0,0,2,1,0,1,0,0,2,2,2,1,0,1,2,1,2,1,5,0,0,1,0,0,2,1,0,1,0,3,0,2,2,1,0,1,2,2,2,1,4,1,1,1,2] (finProdFinEquiv d)
def parent (d : Dart 37) : Dart 37 := finProdFinEquiv.symm (![0,0,1,13,13,6,7,12,6,19,24,10,0,12,2,14,8,21,22,18,23,20,0,22,9,24,10,26,40,39,39,32,33,44,32,45,35,36,33,38,46,40,34,47,19,44,21,46,70,48,62,61,61,54,55,66,54,67,67,58,55,60,68,62,56,69,45,66,47,68,36,70,57,72] (finProdFinEquiv d))
def distance (d : Dart 37) : Nat := ![0,1,2,3,3,4,3,2,4,4,6,7,1,2,3,4,5,5,2,3,3,4,1,2,5,6,7,8,7,8,8,7,6,5,7,6,7,8,6,7,6,7,8,7,4,5,5,6,9,10,9,10,10,9,8,7,9,8,8,9,8,9,8,9,10,9,6,7,7,8,8,9,9,10] (finProdFinEquiv d)

def endpoints (i : Fin 37) : Fin 14 × Fin 14 :=
  let e := (CoalitionGraphCompiler.chainEdges).getD i.val (0,0,0)
  (e.1,e.2.1)

theorem incidence_matches : ∀ d : Dart 37,vertexLabel d=
    if d.2=0 then (endpoints d.1).1 else (endpoints d.1).2 := by decide +kernel

theorem vertex_cycles : vertexCycleCount rotation=14 := by
  exact orbit_count rotation vertexLabel vertexRep vertexDistance
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem face_cycles : boundaryCycleCount rotation (selected Finset.univ)=25 := by
  exact orbit_count (boundaryPermutation rotation (selected Finset.univ)) faceLabel faceRep faceDistance
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem connected : componentCount rotation Finset.univ=1 := by
  exact component_count_one rotation (0,0) parent distance
    (by decide +kernel) (by decide +kernel)

theorem genus_zero : (vertexCycleCount rotation : Int)-37+
    boundaryCycleCount rotation (selected Finset.univ)=2*componentCount rotation Finset.univ := by
  rw [vertex_cycles,face_cycles,connected]
  norm_num

def outerWalk (i : Fin 8) : Dart 37 := finProdFinEquiv.symm (![18,44,66,58,69,47,21,23] i)
def outerNext (i : Fin 8) : Fin 8 := ⟨(i.val+1)%8,Nat.mod_lt _ (by decide)⟩
theorem outer_walk : ∀ i,boundaryPermutation rotation (selected Finset.univ) (outerWalk i)=
    outerWalk (outerNext i) := by decide +kernel
theorem outer_vertices : ∀ i,vertexLabel (outerWalk i)=![0,2,4,6,7,5,3,1] i := by decide +kernel

#print axioms incidence_matches
#print axioms genus_zero
#print axioms outer_walk
theorem rotation_vertex_iff (d e : Dart 37) :
    rotation.SameCycle d e ↔ vertexLabel d=vertexLabel e :=
  sameCycle_iff_label rotation vertexLabel vertexRep vertexDistance
    (by decide +kernel) (by decide +kernel) (by decide +kernel) d e

theorem outer_injective : Function.Injective outerWalk := by decide +kernel

theorem outer_face (d : Dart 37) :
    (boundaryPermutation rotation (selected Finset.univ)).SameCycle (outerWalk 0) d ↔
      ∃ i : Fin 8,outerWalk i=d := by
  rw [sameCycle_iff_label (boundaryPermutation rotation (selected Finset.univ))
    faceLabel faceRep faceDistance (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  exact (show ∀ d : Dart 37,faceLabel (outerWalk 0)=faceLabel d ↔
    ∃ i : Fin 8,outerWalk i=d by decide +kernel) d

#print axioms rotation_vertex_iff
#print axioms outer_face
end Chain

namespace Wheel
def nextTable : Fin 26 → Fin 26 := ![2,25,4,13,6,15,8,17,10,19,24,21,1,14,3,16,5,18,7,20,9,22,11,12,0,23]
def prevTable : Fin 26 → Fin 26 := ![24,12,0,14,2,16,4,18,6,20,8,22,23,3,13,5,15,7,17,9,19,11,21,25,10,1]
def rotation : Equiv.Perm (Dart 13) := tablePermutation nextTable prevTable
  (by decide +kernel) (by decide +kernel)
def vertexLabel (d : Dart 13) : Fin 7 := ![0,1,0,2,0,3,0,4,0,5,0,6,1,2,2,3,3,4,4,5,5,6,6,1,0,1] (finProdFinEquiv d)
def vertexRep (i : Fin 7) : Dart 13 := finProdFinEquiv.symm (![0,1,3,5,7,9,11] i)
def vertexDistance (d : Dart 13) : Nat := ![0,0,1,0,2,0,3,0,4,0,5,0,3,1,2,1,2,1,2,1,2,1,2,2,6,1] (finProdFinEquiv d)
def faceLabel (d : Dart 13) : Fin 8 := ![0,1,2,0,3,2,4,3,5,4,6,5,0,7,2,7,3,7,4,7,5,7,6,7,1,6] (finProdFinEquiv d)
def faceRep (i : Fin 8) : Dart 13 := finProdFinEquiv.symm (![0,1,2,4,6,8,10,13] i)
def faceDistance (d : Dart 13) : Nat := ![0,0,0,2,0,2,0,2,0,2,0,2,1,0,1,5,1,4,1,3,1,2,1,1,1,2] (finProdFinEquiv d)
def parent (d : Dart 13) : Dart 13 := finProdFinEquiv.symm (![0,0,0,2,2,4,4,6,10,8,24,10,1,3,3,5,5,7,7,9,9,11,11,25,0,24] (finProdFinEquiv d))
def distance (d : Dart 13) : Nat := ![0,1,1,2,2,3,3,4,3,4,2,3,2,3,3,4,4,5,5,5,5,4,4,3,1,2] (finProdFinEquiv d)

def endpoints (i : Fin 13) : Fin 7 × Fin 7 :=
  let e := (CoalitionGraphCompiler.wheelEdges 1).getD i.val (0,0,0)
  (e.1,e.2.1)

theorem incidence_matches : ∀ d : Dart 13,vertexLabel d=
    if d.2=0 then (endpoints d.1).1 else (endpoints d.1).2 := by decide +kernel

theorem vertex_cycles : vertexCycleCount rotation=7 := by
  exact orbit_count rotation vertexLabel vertexRep vertexDistance
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem face_cycles : boundaryCycleCount rotation (selected Finset.univ)=8 := by
  exact orbit_count (boundaryPermutation rotation (selected Finset.univ)) faceLabel faceRep faceDistance
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem connected : componentCount rotation Finset.univ=1 := by
  exact component_count_one rotation (0,0) parent distance
    (by decide +kernel) (by decide +kernel)

theorem genus_zero : (vertexCycleCount rotation : Int)-13+
    boundaryCycleCount rotation (selected Finset.univ)=2*componentCount rotation Finset.univ := by
  rw [vertex_cycles,face_cycles,connected]
  norm_num

def outerWalk (i : Fin 6) : Dart 13 := finProdFinEquiv.symm (![13,23,21,19,17,15] i)
def outerNext (i : Fin 6) : Fin 6 := ⟨(i.val+1)%6,Nat.mod_lt _ (by decide)⟩
theorem outer_walk : ∀ i,boundaryPermutation rotation (selected Finset.univ) (outerWalk i)=
    outerWalk (outerNext i) := by decide +kernel
theorem outer_vertices : ∀ i,vertexLabel (outerWalk i)=![2,1,6,5,4,3] i := by decide +kernel

#print axioms incidence_matches
#print axioms genus_zero
#print axioms outer_walk
theorem rotation_vertex_iff (d e : Dart 13) :
    rotation.SameCycle d e ↔ vertexLabel d=vertexLabel e :=
  sameCycle_iff_label rotation vertexLabel vertexRep vertexDistance
    (by decide +kernel) (by decide +kernel) (by decide +kernel) d e

theorem outer_injective : Function.Injective outerWalk := by decide +kernel

theorem outer_face (d : Dart 13) :
    (boundaryPermutation rotation (selected Finset.univ)).SameCycle (outerWalk 0) d ↔
      ∃ i : Fin 6,outerWalk i=d := by
  rw [sameCycle_iff_label (boundaryPermutation rotation (selected Finset.univ))
    faceLabel faceRep faceDistance (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  exact (show ∀ d : Dart 13,faceLabel (outerWalk 0)=faceLabel d ↔
    ∃ i : Fin 6,outerWalk i=d by decide +kernel) d

#print axioms rotation_vertex_iff
#print axioms outer_face

theorem endpoints_scale (C : Int) (i : Fin 13) :
    let e := (CoalitionGraphCompiler.wheelEdges C).getD i.val (0,0,0)
    (e.1,e.2.1)=endpoints i := by
  fin_cases i <;> rfl

end Wheel

end CoalitionRibbonTiles
