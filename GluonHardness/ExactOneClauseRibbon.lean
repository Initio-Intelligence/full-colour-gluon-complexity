import GluonHardness.ExactOneToOrdinarySAT
import GluonHardness.EncodedCNFIndependent
import GluonHardness.CoalitionRibbonCertificates

/-! Explicit incidence patch for one exact-one-three clause replacement.
The three boundary vertices denote literal positions. Global substitution into a
source embedding is a separate theorem; this module supplies its finite tile. -/
noncomputable section
namespace SourceCountingReduction.ExactOneClauseRibbon
open Cslib.Logic.PL Color.MedialNetwork Color.RibbonEuler CombinatorialMap.EdgeInsertion CoalitionRibbonCertificates
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

def nextTable : Fin 18 → Fin 18 := ![16,3,8,5,12,1,0,9,10,7,2,13,14,11,4,17,6,15]
def prevTable : Fin 18 → Fin 18 := ![6,5,10,1,14,3,16,9,2,7,8,13,4,11,12,17,0,15]
def rotation : Equiv.Perm (Dart 9) := tablePermutation nextTable prevTable
  (by decide +kernel) (by decide +kernel)
def endpoints : Fin 9 → Fin 7 × Fin 7 := ![(0,3),(1,3),(2,3),(0,4),(1,4),(1,5),(2,5),(2,6),(0,6)]
def vertexLabel (d : Dart 9) : Fin 7 := ![0,3,1,3,2,3,0,4,1,4,1,5,2,5,2,6,0,6] (finProdFinEquiv d)
def vertexRep (i : Fin 7) : Dart 9 := finProdFinEquiv.symm (![0,2,4,1,7,11,15] i)
def vertexDistance (d : Dart 9) : Nat := ![0,0,0,1,0,2,2,0,1,1,2,0,1,1,2,0,1,1] (finProdFinEquiv d)
def faceLabel (d : Dart 9) : Fin 4 := ![0,1,1,2,2,0,1,3,3,1,2,3,3,2,0,3,3,0] (finProdFinEquiv d)
def faceRep (i : Fin 4) : Dart 9 := finProdFinEquiv.symm (![0,1,3,7] i)
def faceDistance (d : Dart 9) : Nat := ![0,0,3,0,3,1,1,0,5,2,1,4,3,2,2,2,1,3] (finProdFinEquiv d)
def parent (d : Dart 9) : Dart 9 := finProdFinEquiv.symm (![0,0,3,1,5,1,0,6,9,7,2,10,4,12,15,17,0,16] (finProdFinEquiv d))
def distance (d : Dart 9) : Nat := ![0,1,3,2,3,2,1,2,4,3,4,5,4,5,4,3,1,2] (finProdFinEquiv d)

theorem incidence_matches : ∀d : Dart 9,vertexLabel d=
    if d.2=0 then (endpoints d.1).1 else (endpoints d.1).2 := by decide +kernel

theorem vertex_cycles : vertexCycleCount rotation=7 :=
  orbit_count rotation vertexLabel vertexRep vertexDistance
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem face_cycles : boundaryCycleCount rotation (selected Finset.univ)=4 :=
  orbit_count (boundaryPermutation rotation (selected Finset.univ)) faceLabel faceRep faceDistance
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem connected : componentCount rotation Finset.univ=1 :=
  component_count_one rotation (0,0) parent distance (by decide +kernel) (by decide +kernel)

theorem genus_zero : (vertexCycleCount rotation : Int)-9+
    boundaryCycleCount rotation (selected Finset.univ)=2*componentCount rotation Finset.univ := by
  rw [vertex_cycles,face_cycles,connected]
  norm_num

def outerWalk (i : Fin 6) : Dart 9 := finProdFinEquiv.symm (![7,16,15,12,11,8] i)
def outerNext (i : Fin 6) : Fin 6 := ⟨(i.val+1)%6,Nat.mod_lt _ (by decide)⟩
theorem outer_walk : ∀i,boundaryPermutation rotation (selected Finset.univ) (outerWalk i)=
    outerWalk (outerNext i) := by decide +kernel
theorem outer_vertices : ∀i,vertexLabel (outerWalk i)=![4,0,6,2,5,1] i := by decide +kernel
theorem outer_injective : Function.Injective outerWalk := by decide +kernel

theorem rotation_vertex_iff (d e : Dart 9) : rotation.SameCycle d e ↔ vertexLabel d=vertexLabel e :=
  sameCycle_iff_label rotation vertexLabel vertexRep vertexDistance
    (by decide +kernel) (by decide +kernel) (by decide +kernel) d e

theorem outer_face (d : Dart 9) :
    (boundaryPermutation rotation (selected Finset.univ)).SameCycle (outerWalk 0) d ↔
      ∃i : Fin 6,outerWalk i=d := by
  rw [sameCycle_iff_label (boundaryPermutation rotation (selected Finset.univ)) faceLabel faceRep faceDistance
    (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  exact (show ∀d : Dart 9,faceLabel (outerWalk 0)=faceLabel d ↔
    ∃i : Fin 6,outerWalk i=d by decide +kernel) d

/-- Exact literal edge list of the canonical replacement incidence patch. -/
theorem actual_clause_incidence :
    (EncodedCNFIndependent.occurrences (ExactOneToOrdinarySAT.clause [(0,true),(1,true),(2,true)])).map
      (fun o => (o.2.1,3+o.1))=
      (List.ofFn endpoints).map (fun e => (e.1.val,e.2.val)) := by decide +kernel

/-- Arbitrary variable names and signs have the same occurrence-position shape. -/
theorem occurrence_shape (a b c : Literal Nat) :
    (EncodedCNFIndependent.occurrences (ExactOneToOrdinarySAT.clause [a,b,c])).map
      (fun o => (o.1,o.2.1))=
      [(0,a.1),(0,b.1),(0,c.1),(1,a.1),(1,b.1),(2,b.1),(2,c.1),(3,c.1),(3,a.1)] := rfl

/-- Cyclic port order at each of the three literal-position terminals. -/
def terminalDart (i j : Fin 3) : Dart 9 :=
  finProdFinEquiv.symm ((![![0,16,6],![2,8,10],![4,12,14]] : Fin 3 → Fin 3 → Fin 18) i j)
def terminalNext (j : Fin 3) : Fin 3 := ⟨(j.val+1)%3,Nat.mod_lt _ (by decide)⟩
def terminalOuterIndex : Fin 3 → Fin 6 := ![1,5,3]

theorem terminal_rotation : ∀i j,rotation (terminalDart i j)=terminalDart i (terminalNext j) := by
  decide +kernel

theorem terminal_vertex : ∀i j,(vertexLabel (terminalDart i j)).val=i.val := by decide +kernel

theorem terminal_targets : ∀i j,vertexLabel (edgeSwitch (selected Finset.univ) (terminalDart i j))=
    ((![![3,6,4],![3,4,5],![3,5,6]] : Fin 3 → Fin 3 → Fin 7) i j) := by decide +kernel

theorem terminal_outer : ∀i,(vertexLabel (outerWalk (terminalOuterIndex i))).val=i.val := by
  decide +kernel

theorem terminal_complete : ∀d : Dart 9,(vertexLabel d).val<3 ↔
    ∃i j : Fin 3,terminalDart i j=d := by decide +kernel

#print axioms actual_clause_incidence
#print axioms occurrence_shape
#print axioms genus_zero
#print axioms rotation_vertex_iff
#print axioms outer_face
#print axioms terminal_rotation
#print axioms terminal_targets
#print axioms terminal_complete
end SourceCountingReduction.ExactOneClauseRibbon
