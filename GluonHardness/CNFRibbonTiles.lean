import GluonHardness.SubdivisionGraphRibbon
import GluonHardness.CoalitionRibbonCertificates
import GluonHardness.IndependentSetRegularizer

/-! Explicit planar disk tiles for clause cliques with attachment leaves and
for the exact degree-completion gadget. Tables are checked by kernel reduction.
Global attachment and variable-order preservation are separate theorems. -/
noncomputable section
namespace SourceCountingReduction.CNFRibbonTiles
open Color.MedialNetwork Color.RibbonEuler CoalitionRibbonCertificates
open VariableSubdivision SubdivisionInterpolation
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

namespace ClauseOne
def edges : List (Fin 2 × Fin 2) := [(0,1)]
def nextTable : Fin 2 → Fin 2 := ![0,1]
def prevTable : Fin 2 → Fin 2 := ![0,1]
def rotation : Equiv.Perm (Dart 1) := tablePermutation nextTable prevTable
  (by decide +kernel) (by decide +kernel)
def vertexLabel (d : Dart 1) : Fin 2 := ![0,1] (finProdFinEquiv d)
def vertexRep (i : Fin 2) : Dart 1 := finProdFinEquiv.symm (![0,1] i)
def vertexDistance (d : Dart 1) : Nat := ![0,0] (finProdFinEquiv d)
def faceLabel (d : Dart 1) : Fin 1 := ![0,0] (finProdFinEquiv d)
def faceRep (i : Fin 1) : Dart 1 := finProdFinEquiv.symm (![0] i)
def faceDistance (d : Dart 1) : Nat := ![0,1] (finProdFinEquiv d)
def parent (d : Dart 1) : Dart 1 := finProdFinEquiv.symm (![0,0] (finProdFinEquiv d))
def distance (d : Dart 1) : Nat := ![0,1] (finProdFinEquiv d)
def endpoints (i : Fin 1) : Fin 2 × Fin 2 := edges.getD i.val (0,0)
def graph : EdgeList 2 1 := ⟨fun i => (endpoints i).1, fun i => (endpoints i).2⟩
theorem incidence_matches : ∀ d : Dart 1, vertexLabel d =
    if d.2=0 then (endpoints d.1).1 else (endpoints d.1).2 := by decide +kernel
theorem vertex_cycles : vertexCycleCount rotation=2 :=
  orbit_count rotation vertexLabel vertexRep vertexDistance
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem face_cycles : boundaryCycleCount rotation (selected Finset.univ)=1 :=
  orbit_count (boundaryPermutation rotation (selected Finset.univ)) faceLabel faceRep faceDistance
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem connected : componentCount rotation Finset.univ=1 :=
  component_count_one rotation (0,0) parent distance (by decide +kernel) (by decide +kernel)
theorem genus_zero : (vertexCycleCount rotation : Int)-1+
    boundaryCycleCount rotation (selected Finset.univ)=2*componentCount rotation Finset.univ := by
  rw [vertex_cycles,face_cycles,connected]; norm_num
theorem rotation_vertex_iff (d f : Dart 1) : rotation.SameCycle d f ↔ vertexLabel d=vertexLabel f :=
  sameCycle_iff_label rotation vertexLabel vertexRep vertexDistance
    (by decide +kernel) (by decide +kernel) (by decide +kernel) d f
def ribbon : GraphRibbon graph where
  rotation := rotation
  label := vertexLabel
  surjective i := ⟨vertexRep i,(show ∀ i,vertexLabel (vertexRep i)=i by decide +kernel) i⟩
  sameCycle := rotation_vertex_iff
  left := by decide +kernel
  right := by decide +kernel
  euler := genus_zero

def outerWalk (i : Fin 2) : Dart 1 := finProdFinEquiv.symm (![1,0] i)
def outerNext (i : Fin 2) : Fin 2 := ⟨(i.val+1)%2,Nat.mod_lt _ (by decide)⟩
theorem outer_walk : ∀ i,boundaryPermutation rotation (selected Finset.univ) (outerWalk i)=outerWalk (outerNext i) := by decide +kernel
theorem outer_injective : Function.Injective outerWalk := by decide +kernel
theorem outer_face (d : Dart 1) :
    (boundaryPermutation rotation (selected Finset.univ)).SameCycle (outerWalk 0) d ↔
      ∃ i : Fin 2,outerWalk i=d := by
  rw [sameCycle_iff_label (boundaryPermutation rotation (selected Finset.univ))
    faceLabel faceRep faceDistance (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  exact (show ∀ d : Dart 1,faceLabel (outerWalk 0)=faceLabel d ↔
    ∃ i : Fin 2,outerWalk i=d by decide +kernel) d
def terminal (i : Fin 1) : Dart 1 := finProdFinEquiv.symm (![1] i)
theorem terminal_vertices : ∀ i,(vertexLabel (terminal i)).val=1+i.val := by decide +kernel
theorem terminal_order : ∀ i : Fin 1,
    (boundaryPermutation rotation (selected Finset.univ)^(3*i.val)) (terminal 0)=terminal i := by decide +kernel
theorem terminal_outer : ∀ i : Fin 1,∃ j : Fin 2,outerWalk j=terminal i := by decide +kernel
#print axioms incidence_matches
#print axioms vertex_cycles
#print axioms face_cycles
#print axioms connected
#print axioms genus_zero
#print axioms rotation_vertex_iff
#print axioms ribbon
#print axioms outer_walk
#print axioms outer_injective
#print axioms outer_face
#print axioms terminal_vertices
#print axioms terminal_order
#print axioms terminal_outer
end ClauseOne

namespace ClauseTwo
def edges : List (Fin 4 × Fin 4) := [(0,1),(0,2),(1,3)]
def nextTable : Fin 6 → Fin 6 := ![2,4,0,3,1,5]
def prevTable : Fin 6 → Fin 6 := ![2,4,0,3,1,5]
def rotation : Equiv.Perm (Dart 3) := tablePermutation nextTable prevTable
  (by decide +kernel) (by decide +kernel)
def vertexLabel (d : Dart 3) : Fin 4 := ![0,1,0,2,1,3] (finProdFinEquiv d)
def vertexRep (i : Fin 4) : Dart 3 := finProdFinEquiv.symm (![0,1,3,5] i)
def vertexDistance (d : Dart 3) : Nat := ![0,0,1,0,1,0] (finProdFinEquiv d)
def faceLabel (d : Dart 3) : Fin 1 := ![0,0,0,0,0,0] (finProdFinEquiv d)
def faceRep (i : Fin 1) : Dart 3 := finProdFinEquiv.symm (![0] i)
def faceDistance (d : Dart 3) : Nat := ![0,3,4,5,1,2] (finProdFinEquiv d)
def parent (d : Dart 3) : Dart 3 := finProdFinEquiv.symm (![0,0,0,2,1,4] (finProdFinEquiv d))
def distance (d : Dart 3) : Nat := ![0,1,1,2,2,3] (finProdFinEquiv d)
def endpoints (i : Fin 3) : Fin 4 × Fin 4 := edges.getD i.val (0,0)
def graph : EdgeList 4 3 := ⟨fun i => (endpoints i).1, fun i => (endpoints i).2⟩
theorem incidence_matches : ∀ d : Dart 3, vertexLabel d =
    if d.2=0 then (endpoints d.1).1 else (endpoints d.1).2 := by decide +kernel
theorem vertex_cycles : vertexCycleCount rotation=4 :=
  orbit_count rotation vertexLabel vertexRep vertexDistance
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem face_cycles : boundaryCycleCount rotation (selected Finset.univ)=1 :=
  orbit_count (boundaryPermutation rotation (selected Finset.univ)) faceLabel faceRep faceDistance
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem connected : componentCount rotation Finset.univ=1 :=
  component_count_one rotation (0,0) parent distance (by decide +kernel) (by decide +kernel)
theorem genus_zero : (vertexCycleCount rotation : Int)-3+
    boundaryCycleCount rotation (selected Finset.univ)=2*componentCount rotation Finset.univ := by
  rw [vertex_cycles,face_cycles,connected]; norm_num
theorem rotation_vertex_iff (d f : Dart 3) : rotation.SameCycle d f ↔ vertexLabel d=vertexLabel f :=
  sameCycle_iff_label rotation vertexLabel vertexRep vertexDistance
    (by decide +kernel) (by decide +kernel) (by decide +kernel) d f
def ribbon : GraphRibbon graph where
  rotation := rotation
  label := vertexLabel
  surjective i := ⟨vertexRep i,(show ∀ i,vertexLabel (vertexRep i)=i by decide +kernel) i⟩
  sameCycle := rotation_vertex_iff
  left := by decide +kernel
  right := by decide +kernel
  euler := genus_zero

def outerWalk (i : Fin 6) : Dart 3 := finProdFinEquiv.symm (![3,0,4,5,1,2] i)
def outerNext (i : Fin 6) : Fin 6 := ⟨(i.val+1)%6,Nat.mod_lt _ (by decide)⟩
theorem outer_walk : ∀ i,boundaryPermutation rotation (selected Finset.univ) (outerWalk i)=outerWalk (outerNext i) := by decide +kernel
theorem outer_injective : Function.Injective outerWalk := by decide +kernel
theorem outer_face (d : Dart 3) :
    (boundaryPermutation rotation (selected Finset.univ)).SameCycle (outerWalk 0) d ↔
      ∃ i : Fin 6,outerWalk i=d := by
  rw [sameCycle_iff_label (boundaryPermutation rotation (selected Finset.univ))
    faceLabel faceRep faceDistance (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  exact (show ∀ d : Dart 3,faceLabel (outerWalk 0)=faceLabel d ↔
    ∃ i : Fin 6,outerWalk i=d by decide +kernel) d
def terminal (i : Fin 2) : Dart 3 := finProdFinEquiv.symm (![3,5] i)
theorem terminal_vertices : ∀ i,(vertexLabel (terminal i)).val=2+i.val := by decide +kernel
theorem terminal_order : ∀ i : Fin 2,
    (boundaryPermutation rotation (selected Finset.univ)^(3*i.val)) (terminal 0)=terminal i := by decide +kernel
theorem terminal_outer : ∀ i : Fin 2,∃ j : Fin 6,outerWalk j=terminal i := by decide +kernel
#print axioms incidence_matches
#print axioms vertex_cycles
#print axioms face_cycles
#print axioms connected
#print axioms genus_zero
#print axioms rotation_vertex_iff
#print axioms ribbon
#print axioms outer_walk
#print axioms outer_injective
#print axioms outer_face
#print axioms terminal_vertices
#print axioms terminal_order
#print axioms terminal_outer
end ClauseTwo

namespace ClauseThree
def edges : List (Fin 6 × Fin 6) := [(0,1),(0,2),(1,2),(0,3),(1,4),(2,5)]
def nextTable : Fin 12 → Fin 12 := ![6,4,0,10,8,3,2,7,1,9,5,11]
def prevTable : Fin 12 → Fin 12 := ![2,8,6,5,1,10,0,7,4,9,3,11]
def rotation : Equiv.Perm (Dart 6) := tablePermutation nextTable prevTable
  (by decide +kernel) (by decide +kernel)
def vertexLabel (d : Dart 6) : Fin 6 := ![0,1,0,2,1,2,0,3,1,4,2,5] (finProdFinEquiv d)
def vertexRep (i : Fin 6) : Dart 6 := finProdFinEquiv.symm (![0,1,3,7,9,11] i)
def vertexDistance (d : Dart 6) : Nat := ![0,0,2,0,1,2,1,0,2,0,1,0] (finProdFinEquiv d)
def faceLabel (d : Dart 6) : Fin 2 := ![0,1,1,0,0,1,0,0,0,0,0,0] (finProdFinEquiv d)
def faceRep (i : Fin 2) : Dart 6 := finProdFinEquiv.symm (![0,1] i)
def faceDistance (d : Dart 6) : Nat := ![0,0,1,6,3,2,7,8,1,2,4,5] (finProdFinEquiv d)
def parent (d : Dart 6) : Dart 6 := finProdFinEquiv.symm (![0,0,0,2,1,3,0,6,1,8,3,10] (finProdFinEquiv d))
def distance (d : Dart 6) : Nat := ![0,1,1,2,2,3,1,2,2,3,3,4] (finProdFinEquiv d)
def endpoints (i : Fin 6) : Fin 6 × Fin 6 := edges.getD i.val (0,0)
def graph : EdgeList 6 6 := ⟨fun i => (endpoints i).1, fun i => (endpoints i).2⟩
theorem incidence_matches : ∀ d : Dart 6, vertexLabel d =
    if d.2=0 then (endpoints d.1).1 else (endpoints d.1).2 := by decide +kernel
theorem vertex_cycles : vertexCycleCount rotation=6 :=
  orbit_count rotation vertexLabel vertexRep vertexDistance
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem face_cycles : boundaryCycleCount rotation (selected Finset.univ)=2 :=
  orbit_count (boundaryPermutation rotation (selected Finset.univ)) faceLabel faceRep faceDistance
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem connected : componentCount rotation Finset.univ=1 :=
  component_count_one rotation (0,0) parent distance (by decide +kernel) (by decide +kernel)
theorem genus_zero : (vertexCycleCount rotation : Int)-6+
    boundaryCycleCount rotation (selected Finset.univ)=2*componentCount rotation Finset.univ := by
  rw [vertex_cycles,face_cycles,connected]; norm_num
theorem rotation_vertex_iff (d f : Dart 6) : rotation.SameCycle d f ↔ vertexLabel d=vertexLabel f :=
  sameCycle_iff_label rotation vertexLabel vertexRep vertexDistance
    (by decide +kernel) (by decide +kernel) (by decide +kernel) d f
def ribbon : GraphRibbon graph where
  rotation := rotation
  label := vertexLabel
  surjective i := ⟨vertexRep i,(show ∀ i,vertexLabel (vertexRep i)=i by decide +kernel) i⟩
  sameCycle := rotation_vertex_iff
  left := by decide +kernel
  right := by decide +kernel
  euler := genus_zero

def outerWalk (i : Fin 9) : Dart 6 := finProdFinEquiv.symm (![7,0,8,9,4,10,11,3,6] i)
def outerNext (i : Fin 9) : Fin 9 := ⟨(i.val+1)%9,Nat.mod_lt _ (by decide)⟩
theorem outer_walk : ∀ i,boundaryPermutation rotation (selected Finset.univ) (outerWalk i)=outerWalk (outerNext i) := by decide +kernel
theorem outer_injective : Function.Injective outerWalk := by decide +kernel
theorem outer_face (d : Dart 6) :
    (boundaryPermutation rotation (selected Finset.univ)).SameCycle (outerWalk 0) d ↔
      ∃ i : Fin 9,outerWalk i=d := by
  rw [sameCycle_iff_label (boundaryPermutation rotation (selected Finset.univ))
    faceLabel faceRep faceDistance (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  exact (show ∀ d : Dart 6,faceLabel (outerWalk 0)=faceLabel d ↔
    ∃ i : Fin 9,outerWalk i=d by decide +kernel) d
def terminal (i : Fin 3) : Dart 6 := finProdFinEquiv.symm (![7,9,11] i)
theorem terminal_vertices : ∀ i,(vertexLabel (terminal i)).val=3+i.val := by decide +kernel
theorem terminal_order : ∀ i : Fin 3,
    (boundaryPermutation rotation (selected Finset.univ)^(3*i.val)) (terminal 0)=terminal i := by decide +kernel
theorem terminal_outer : ∀ i : Fin 3,∃ j : Fin 9,outerWalk j=terminal i := by decide +kernel
#print axioms incidence_matches
#print axioms vertex_cycles
#print axioms face_cycles
#print axioms connected
#print axioms genus_zero
#print axioms rotation_vertex_iff
#print axioms ribbon
#print axioms outer_walk
#print axioms outer_injective
#print axioms outer_face
#print axioms terminal_vertices
#print axioms terminal_order
#print axioms terminal_outer
end ClauseThree

namespace Regularizer
def edges : List (Fin 5 × Fin 5) := [(0,1),(0,2),(1,3),(1,4),(2,3),(2,4),(3,4)]
def nextTable : Fin 14 → Fin 14 := ![2,6,0,8,1,12,4,11,10,5,3,13,9,7]
def prevTable : Fin 14 → Fin 14 := ![2,4,0,10,6,9,1,13,3,12,8,7,5,11]
def rotation : Equiv.Perm (Dart 7) := tablePermutation nextTable prevTable
  (by decide +kernel) (by decide +kernel)
def vertexLabel (d : Dart 7) : Fin 5 := ![0,1,0,2,1,3,1,4,2,3,2,4,3,4] (finProdFinEquiv d)
def vertexRep (i : Fin 5) : Dart 7 := finProdFinEquiv.symm (![0,1,3,5,7] i)
def vertexDistance (d : Dart 7) : Nat := ![0,0,1,0,2,0,1,0,1,2,2,1,1,2] (finProdFinEquiv d)
def faceLabel (d : Dart 7) : Fin 4 := ![0,1,1,0,0,2,2,1,3,0,1,3,3,2] (finProdFinEquiv d)
def faceRep (i : Fin 4) : Dart 7 := finProdFinEquiv.symm (![0,1,5,8] i)
def faceDistance (d : Dart 7) : Nat := ![0,0,1,3,1,0,1,3,0,2,2,2,1,2] (finProdFinEquiv d)
def parent (d : Dart 7) : Dart 7 := finProdFinEquiv.symm (![0,0,0,2,1,4,1,6,3,8,3,10,5,7] (finProdFinEquiv d))
def distance (d : Dart 7) : Nat := ![0,1,1,2,2,3,2,3,3,4,3,4,4,4] (finProdFinEquiv d)
def endpoints (i : Fin 7) : Fin 5 × Fin 5 := edges.getD i.val (0,0)
def graph : EdgeList 5 7 := ⟨fun i => (endpoints i).1, fun i => (endpoints i).2⟩
theorem incidence_matches : ∀ d : Dart 7, vertexLabel d =
    if d.2=0 then (endpoints d.1).1 else (endpoints d.1).2 := by decide +kernel
theorem vertex_cycles : vertexCycleCount rotation=5 :=
  orbit_count rotation vertexLabel vertexRep vertexDistance
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem face_cycles : boundaryCycleCount rotation (selected Finset.univ)=4 :=
  orbit_count (boundaryPermutation rotation (selected Finset.univ)) faceLabel faceRep faceDistance
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem connected : componentCount rotation Finset.univ=1 :=
  component_count_one rotation (0,0) parent distance (by decide +kernel) (by decide +kernel)
theorem genus_zero : (vertexCycleCount rotation : Int)-7+
    boundaryCycleCount rotation (selected Finset.univ)=2*componentCount rotation Finset.univ := by
  rw [vertex_cycles,face_cycles,connected]; norm_num
theorem rotation_vertex_iff (d f : Dart 7) : rotation.SameCycle d f ↔ vertexLabel d=vertexLabel f :=
  sameCycle_iff_label rotation vertexLabel vertexRep vertexDistance
    (by decide +kernel) (by decide +kernel) (by decide +kernel) d f
def ribbon : GraphRibbon graph where
  rotation := rotation
  label := vertexLabel
  surjective i := ⟨vertexRep i,(show ∀ i,vertexLabel (vertexRep i)=i by decide +kernel) i⟩
  sameCycle := rotation_vertex_iff
  left := by decide +kernel
  right := by decide +kernel
  euler := genus_zero

def outerWalk (i : Fin 4) : Dart 7 := finProdFinEquiv.symm (![0,4,9,3] i)
def outerNext (i : Fin 4) : Fin 4 := ⟨(i.val+1)%4,Nat.mod_lt _ (by decide)⟩
theorem outer_walk : ∀ i,boundaryPermutation rotation (selected Finset.univ) (outerWalk i)=outerWalk (outerNext i) := by decide +kernel
theorem outer_injective : Function.Injective outerWalk := by decide +kernel
theorem outer_face (d : Dart 7) :
    (boundaryPermutation rotation (selected Finset.univ)).SameCycle (outerWalk 0) d ↔
      ∃ i : Fin 4,outerWalk i=d := by
  rw [sameCycle_iff_label (boundaryPermutation rotation (selected Finset.univ))
    faceLabel faceRep faceDistance (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  exact (show ∀ d : Dart 7,faceLabel (outerWalk 0)=faceLabel d ↔
    ∃ i : Fin 4,outerWalk i=d by decide +kernel) d
theorem edges_match_regularizer : edges=IndependentSetRegularizer.edges := rfl
theorem attachment_outer : vertexLabel (outerWalk 0)=0 := rfl
#print axioms incidence_matches
#print axioms vertex_cycles
#print axioms face_cycles
#print axioms connected
#print axioms genus_zero
#print axioms rotation_vertex_iff
#print axioms ribbon
#print axioms outer_walk
#print axioms outer_injective
#print axioms outer_face
#print axioms edges_match_regularizer
#print axioms attachment_outer
end Regularizer
end SourceCountingReduction.CNFRibbonTiles
