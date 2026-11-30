import GluonHardness.CNFRibbonTiles

/-! The exact seven-edge degree-completion gadget with its eighth attachment
edge and a distinguished degree-one source terminal. The terminal is vertex5;
vertices0..4 are the actual gadget vertices used by EncodedISRegularizer. -/
noncomputable section
namespace SourceCountingReduction.CubicRegularizerRibbon.Tile
open Color.MedialNetwork Color.RibbonEuler CoalitionRibbonCertificates
open VariableSubdivision SubdivisionInterpolation CombinatorialMap.EdgeInsertion

def edges : List (Fin 6 × Fin 6) :=
  [(0,1),(0,2),(1,3),(1,4),(2,3),(2,4),(3,4),(5,0)]
def nextTable : Fin 16 → Fin 16 := ![15,6,0,8,1,12,4,11,10,5,3,13,9,7,14,2]
def prevTable : Fin 16 → Fin 16 := ![2,4,15,10,6,9,1,13,3,12,8,7,5,11,14,0]
def rotation : Equiv.Perm (Dart 8) := tablePermutation nextTable prevTable
  (by decide +kernel) (by decide +kernel)
def vertexLabel (d : Dart 8) : Fin 6 := ![0,1,0,2,1,3,1,4,2,3,2,4,3,4,5,0] (finProdFinEquiv d)
def vertexRep (i : Fin 6) : Dart 8 := finProdFinEquiv.symm (![0,1,3,5,7,14] i)
def vertexDistance (d : Dart 8) : Nat := ![0,0,2,0,2,0,1,0,1,2,2,1,1,2,0,1] (finProdFinEquiv d)
def faceLabel (d : Dart 8) : Fin 4 := ![0,1,1,0,0,2,2,1,3,0,1,3,3,2,0,0] (finProdFinEquiv d)
def faceRep (i : Fin 4) : Dart 8 := finProdFinEquiv.symm (![0,1,5,8] i)
def faceDistance (d : Dart 8) : Nat := ![0,0,1,3,1,0,1,3,0,2,2,2,1,2,5,4] (finProdFinEquiv d)
def parent (d : Dart 8) : Dart 8 := finProdFinEquiv.symm (![15,0,15,2,1,4,1,6,3,8,3,10,9,11,14,14] (finProdFinEquiv d))
def distance (d : Dart 8) : Nat := ![2,3,2,3,4,5,4,5,4,5,4,5,6,6,0,1] (finProdFinEquiv d)
def terminal : Dart 8 := (7,0)
def endpoints (i : Fin 8) : Fin 6 × Fin 6 := edges.getD i.val (0,0)
def graph : EdgeList 6 8 := ⟨fun i => (endpoints i).1,fun i => (endpoints i).2⟩

theorem incidence_matches : ∀ d : Dart 8,vertexLabel d=
    if d.2=0 then (endpoints d.1).1 else (endpoints d.1).2 := by decide +kernel
theorem vertex_cycles : vertexCycleCount rotation=6 :=
  orbit_count rotation vertexLabel vertexRep vertexDistance
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem face_cycles : boundaryCycleCount rotation (selected Finset.univ)=4 :=
  orbit_count (boundaryPermutation rotation (selected Finset.univ)) faceLabel faceRep faceDistance
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem connected : componentCount rotation Finset.univ=1 :=
  component_count_one rotation terminal parent distance (by decide +kernel) (by decide +kernel)
theorem genus_zero : (vertexCycleCount rotation : Int)-8+
    boundaryCycleCount rotation (selected Finset.univ)=2*componentCount rotation Finset.univ := by
  rw [vertex_cycles,face_cycles,connected]
  norm_num
theorem vertex_sameCycle (d f : Dart 8) : rotation.SameCycle d f ↔ vertexLabel d=vertexLabel f :=
  sameCycle_iff_label rotation vertexLabel vertexRep vertexDistance
    (by decide +kernel) (by decide +kernel) (by decide +kernel) d f
def ribbon : GraphRibbon graph where
  rotation := rotation
  label := vertexLabel
  surjective i := ⟨vertexRep i,(show ∀ i,vertexLabel (vertexRep i)=i by decide +kernel) i⟩
  sameCycle := vertex_sameCycle
  left := by decide +kernel
  right := by decide +kernel
  euler := genus_zero

theorem terminal_fixed : rotation terminal=terminal := by decide +kernel
theorem terminal_label : vertexLabel terminal=5 := rfl
theorem terminal_unique : ∀ d : Dart 8,vertexLabel d=5 ↔ d=terminal := by decide +kernel
theorem vertex_rep_label : ∀ v : Fin 6,vertexLabel (vertexRep v)=v := by decide +kernel
theorem gadget_edges : edges.take 7=
    IndependentSetRegularizer.edges.map (fun e => (e.1.castSucc,e.2.castSucc)) := rfl
theorem attachment_edge : endpoints 7=(5,0) := rfl

#print axioms ribbon
#print axioms terminal_unique
#print axioms gadget_edges
#print axioms attachment_edge
end SourceCountingReduction.CubicRegularizerRibbon.Tile
