import GluonHardness.CNFOrderedRibbonGraph
import GluonHardness.CNFOrderedRibbonSelection
import GluonHardness.CNFOrderedRibbonEuler
import GluonHardness.RibbonSubgraph

/-! Apply actual first-return edge deletion to the auxiliary occurrence graph,
retaining every original vertex and the original numbered endpoint labels.
The remaining comparison with the executable edge-list ordering is separate. -/
noncomputable section
namespace SourceCountingReduction.CNFOrderedRibbon
open CoalitionRibbonSplice CombinatorialMap.EdgeInsertion
open Color.MedialNetwork Color.RibbonEuler SubdivisionInterpolation VariableSubdivision

def selectedEdges {O : Nat} (θ : Equiv.Perm (Fin O)) : Finset (Fin (O*4)) := by
  classical
  exact Finset.univ.filter (fun e =>
    (finProdFinEquiv.symm e).2≠3 ∨ keepClause θ (finProdFinEquiv.symm e).1)

theorem mem_selectedEdges {O : Nat} (θ : Equiv.Perm (Fin O)) (o : Fin O) (j : Fin 4) :
    finProdFinEquiv (o,j)∈selectedEdges θ ↔ j≠3 ∨ keepClause θ o := by
  simp only [selectedEdges,Finset.mem_filter,Finset.mem_univ,true_and,Equiv.symm_apply_apply]

theorem dartEnumeration_pair {O : Nat} (o : Fin O) (j : Fin 4) (s : Fin 2) :
    dartEnumeration O (o,finProdFinEquiv (j,s))=(finProdFinEquiv (o,j),s) := by
  rw [←dartEnumeration_symm_pair,Equiv.apply_symm_apply]

theorem vertexRep_selected {O : Nat} (θ : Equiv.Perm (Fin O)) (v : Vertices O) :
    dartEnumeration O (vertexRep v)∈RibbonEdgeDeletion.selectedDarts (selectedEdges θ) := by
  rcases v with ⟨o,j⟩
  rw [RibbonEdgeDeletion.mem_selectedDarts]
  fin_cases j
  · change (dartEnumeration O (o,finProdFinEquiv ((0 : Fin 4),(0 : Fin 2)))).1∈selectedEdges θ
    rw [dartEnumeration_pair]
    exact (mem_selectedEdges θ o 0).mpr (Or.inl (by decide))
  · change (dartEnumeration O (o,finProdFinEquiv ((1 : Fin 4),(0 : Fin 2)))).1∈selectedEdges θ
    rw [dartEnumeration_pair]
    exact (mem_selectedEdges θ o 1).mpr (Or.inl (by decide))
  · change (dartEnumeration O (o,finProdFinEquiv ((2 : Fin 4),(1 : Fin 2)))).1∈selectedEdges θ
    rw [dartEnumeration_pair]
    exact (mem_selectedEdges θ o 2).mpr (Or.inl (by decide))

def selectedLabel {O : Nat} (ν θ : Equiv.Perm (Fin O)) (sign : Fin O → Bool)
    (d : Dart (selectedEdges θ).card) : Fin (O*3) :=
  numberedLabel ν θ sign ((RibbonEdgeDeletion.enumeration (selectedEdges θ)).symm d).val

def selectedGraph {O : Nat} (ν θ : Equiv.Perm (Fin O)) (sign : Fin O → Bool) :
    EdgeList (O*3) (selectedEdges θ).card where
  left i := (graph ν θ sign).left ((RibbonEdgeDeletion.edgeIndex (selectedEdges θ)).symm i).val
  right i := (graph ν θ sign).right ((RibbonEdgeDeletion.edgeIndex (selectedEdges θ)).symm i).val

theorem selectedLabel_surjective {O : Nat} (ν θ : Equiv.Perm (Fin O)) (sign : Fin O → Bool) :
    Function.Surjective (selectedLabel ν θ sign) := by
  intro v
  let p : Vertices O := finProdFinEquiv.symm v
  let d : RibbonEdgeDeletion.selectedDarts (selectedEdges θ) :=
    ⟨dartEnumeration O (vertexRep p),vertexRep_selected θ p⟩
  refine ⟨RibbonEdgeDeletion.enumeration (selectedEdges θ) d,?_⟩
  simp only [selectedLabel,Equiv.symm_apply_apply]
  change numberedLabel ν θ sign (dartEnumeration O (vertexRep p))=v
  simp only [numberedLabel,Equiv.symm_apply_apply,vertex_rep,p,Equiv.apply_symm_apply]

theorem selectedLabel_sameCycle {O : Nat} (ν θ : Equiv.Perm (Fin O)) (sign : Fin O → Bool)
    (d f : Dart (selectedEdges θ).card) :
    (RibbonEdgeDeletion.rotation (standardRotation ν θ sign) (selectedEdges θ)).SameCycle d f ↔
      selectedLabel ν θ sign d=selectedLabel ν θ sign f := by
  have ht := sameCycle_transport (RibbonEdgeDeletion.enumeration (selectedEdges θ))
    (RibbonEdgeDeletion.rawRotation (standardRotation ν θ sign) (selectedEdges θ))
    (RibbonEdgeDeletion.rotation (standardRotation ν θ sign) (selectedEdges θ))
    (RibbonEdgeDeletion.enumeration_rotation (standardRotation ν θ sign) (selectedEdges θ))
    ((RibbonEdgeDeletion.enumeration (selectedEdges θ)).symm d)
    ((RibbonEdgeDeletion.enumeration (selectedEdges θ)).symm f)
  simp only [Equiv.apply_symm_apply] at ht
  rw [←ht]
  change (PermutationFirstReturn.restrict (standardRotation ν θ sign)
    (RibbonEdgeDeletion.selectedDarts (selectedEdges θ))).SameCycle _ _ ↔ _
  rw [PermutationFirstReturn.sameCycle_iff,numberedLabel_sameCycle]
  rfl

def selectedRibbon {O : Nat} (ν θ : Equiv.Perm (Fin O)) (sign : Fin O → Bool)
    (hsource : (orbitCount ν : Int)+orbitCount θ-O+orbitCount (ClauseRibbon.face ν θ)=
      2*Fintype.card (PairComponents ν θ)) : GraphRibbon (selectedGraph ν θ sign) where
  rotation := RibbonEdgeDeletion.rotation (standardRotation ν θ sign) (selectedEdges θ)
  label := selectedLabel ν θ sign
  surjective := selectedLabel_surjective ν θ sign
  sameCycle := selectedLabel_sameCycle ν θ sign
  left _ := rfl
  right _ := rfl
  euler := RibbonEdgeDeletion.genus_zero (standardRotation ν θ sign) (selectedEdges θ)
    (standard_genus_zero ν θ sign hsource)

def selectedRibbonOfIncidence {O : Nat} (ν θ : Equiv.Perm (Fin O)) (sign : Fin O → Bool)
    (hsource : (orbitCount (ClauseRibbon.incidenceRotation ν θ) : Int)-O+
      orbitCount (ClauseRibbon.face ν θ)=
        2*Fintype.card (PairComponents (ClauseRibbon.incidenceRotation ν θ) ClauseRibbon.flip)) :
    GraphRibbon (selectedGraph ν θ sign) :=
  selectedRibbon ν θ sign (by
    simpa only [ClauseRibbon.incidence_count,Nat.cast_add,incidence_components] using hsource)

theorem selectedGraph_left {O : Nat} (ν θ : Equiv.Perm (Fin O)) (sign : Fin O → Bool)
    (i : Fin (selectedEdges θ).card) : (selectedGraph ν θ sign).left i=
      (graph ν θ sign).left ((RibbonEdgeDeletion.edgeIndex (selectedEdges θ)).symm i).val := rfl

theorem selectedGraph_right {O : Nat} (ν θ : Equiv.Perm (Fin O)) (sign : Fin O → Bool)
    (i : Fin (selectedEdges θ).card) : (selectedGraph ν θ sign).right i=
      (graph ν θ sign).right ((RibbonEdgeDeletion.edgeIndex (selectedEdges θ)).symm i).val := rfl

#print axioms selectedRibbon
#print axioms selectedRibbonOfIncidence
#print axioms selectedGraph_left
#print axioms selectedGraph_right
end SourceCountingReduction.CNFOrderedRibbon
