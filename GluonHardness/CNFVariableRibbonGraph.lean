import GluonHardness.CNFVariableRibbonPorts
import GluonHardness.SubdivisionGraphRibbon

/-! The signed variable-cycle disk as a ribbon of a literal numbered edge list.
The third edge is oriented from its Boolean endpoint to its clause attachment;
the encoded CNF compiler uses the reverse orientation for that undirected edge. -/
noncomputable section
namespace SourceCountingReduction.CNFVariableRibbon
open CoalitionRibbonCertificates CoalitionRibbonSplice CombinatorialMap.EdgeInsertion
open Color.MedialNetwork Color.RibbonEuler SubdivisionInterpolation VariableSubdivision

def dartEnumeration (O : Nat) : Darts O ≃ Dart (O*3) :=
  (localSplit O 3).trans (Equiv.prodCongr finProdFinEquiv (Equiv.refl _))

def standardRotation {O : Nat} (ν : Equiv.Perm (Fin O)) (sign : Fin O → Bool) :
    Equiv.Perm (Dart (O*3)) :=
  ((dartEnumeration O).symm.trans (rotation ν sign)).trans (dartEnumeration O)

theorem dartEnumeration_flip {O : Nat} (d : Darts O) :
    dartEnumeration O (flip d)=edgeSwitch (fun _ => true) (dartEnumeration O d) := by
  rcases d with ⟨o,i⟩
  fin_cases i <;> rfl

theorem dartEnumeration_rotation {O : Nat} (ν : Equiv.Perm (Fin O)) (sign : Fin O → Bool)
    (d : Darts O) :
    dartEnumeration O (rotation ν sign d)=standardRotation ν sign (dartEnumeration O d) := by
  simp [standardRotation]

theorem dartEnumeration_boundary {O : Nat} (ν : Equiv.Perm (Fin O)) (sign : Fin O → Bool)
    (d : Darts O) : dartEnumeration O (boundary ν sign d)=
      boundaryPermutation (standardRotation ν sign) (selected Finset.univ) (dartEnumeration O d) := by
  change dartEnumeration O ((rotation ν sign).symm (flip d))=
    dartEnumeration O ((rotation ν sign).symm ((dartEnumeration O).symm
      (edgeSwitch (selected Finset.univ) (dartEnumeration O d))))
  rw [edgeSwitch_full,←dartEnumeration_flip,Equiv.symm_apply_apply]

theorem dartEnumeration_symm_pair {O : Nat} (o : Fin O) (j : Fin 3) (s : Fin 2) :
    (dartEnumeration O).symm (finProdFinEquiv (o,j),s)=(o,finProdFinEquiv (j,s)) := by
  change (localSplit O 3).symm ((finProdFinEquiv).symm (finProdFinEquiv (o,j)),s)=_
  rw [Equiv.symm_apply_apply]
  rfl

def numberedLabel {O : Nat} (ν : Equiv.Perm (Fin O)) (sign : Fin O → Bool)
    (d : Dart (O*3)) : Fin (O*3) :=
  finProdFinEquiv (vertexLabel ν sign ((dartEnumeration O).symm d))

def graph {O : Nat} (ν : Equiv.Perm (Fin O)) (sign : Fin O → Bool) : EdgeList (O*3) (O*3) where
  left e := numberedLabel ν sign (e,0)
  right e := numberedLabel ν sign (e,1)

theorem numberedLabel_surjective {O : Nat} (ν : Equiv.Perm (Fin O)) (sign : Fin O → Bool) :
    Function.Surjective (numberedLabel ν sign) := by
  intro v
  refine ⟨dartEnumeration O (vertexRep (finProdFinEquiv.symm v)),?_⟩
  simp only [numberedLabel,Equiv.symm_apply_apply,vertex_rep,Equiv.apply_symm_apply]

theorem numberedLabel_sameCycle {O : Nat} (ν : Equiv.Perm (Fin O)) (sign : Fin O → Bool)
    (d f : Dart (O*3)) :
    (standardRotation ν sign).SameCycle d f ↔ numberedLabel ν sign d=numberedLabel ν sign f := by
  obtain ⟨d,rfl⟩ := (dartEnumeration O).surjective d
  obtain ⟨f,rfl⟩ := (dartEnumeration O).surjective f
  rw [←sameCycle_transport (dartEnumeration O) (rotation ν sign) (standardRotation ν sign)
    (dartEnumeration_rotation ν sign)]
  simp only [numberedLabel,Equiv.symm_apply_apply]
  exact sameCycle_iff_label (rotation ν sign) (fun d => finProdFinEquiv (vertexLabel ν sign d))
    (fun i => vertexRep (finProdFinEquiv.symm i)) vertexDistance
    (fun i => by rw [vertex_rep,Equiv.apply_symm_apply])
    (fun d => by rw [vertex_step])
    (fun d => by rw [Equiv.symm_apply_apply,vertex_reach]) d f

theorem standard_genus_zero {O : Nat} (ν : Equiv.Perm (Fin O)) (sign : Fin O → Bool) :
    (vertexCycleCount (standardRotation ν sign) : Int)-(O*3)+
      boundaryCycleCount (standardRotation ν sign) (selected Finset.univ)=
      2*Color.RibbonEuler.componentCount (standardRotation ν sign) Finset.univ := by
  have hv := Fintype.card_congr (cycleTransport (dartEnumeration O)
    (rotation ν sign) (standardRotation ν sign) (dartEnumeration_rotation ν sign))
  have hf := Fintype.card_congr (cycleTransport (dartEnumeration O)
    (boundary ν sign) (boundaryPermutation (standardRotation ν sign) (selected Finset.univ))
    (dartEnumeration_boundary ν sign))
  have hc := Fintype.card_congr ((pairTransport (dartEnumeration O)
    (rotation ν sign) flip (standardRotation ν sign) (edgeSwitch (fun _ => true))
    (dartEnumeration_rotation ν sign) dartEnumeration_flip).trans
      (standardComponents (standardRotation ν sign)))
  change orbitCount (rotation ν sign)=vertexCycleCount (standardRotation ν sign) at hv
  change orbitCount (boundary ν sign)=
    boundaryCycleCount (standardRotation ν sign) (selected Finset.univ) at hf
  change Fintype.card (PairComponents (rotation ν sign) flip)=
    Color.RibbonEuler.componentCount (standardRotation ν sign) Finset.univ at hc
  rw [←hv,←hf,←hc]
  simpa only [mul_comm] using genus_zero ν sign

def ribbon {O : Nat} (ν : Equiv.Perm (Fin O)) (sign : Fin O → Bool) : GraphRibbon (graph ν sign) where
  rotation := standardRotation ν sign
  label := numberedLabel ν sign
  surjective := numberedLabel_surjective ν sign
  sameCycle := numberedLabel_sameCycle ν sign
  left _ := rfl
  right _ := rfl
  euler := standard_genus_zero ν sign

theorem graph_pair {O : Nat} (ν : Equiv.Perm (Fin O)) (sign : Fin O → Bool) (o : Fin O) :
    (graph ν sign).left (finProdFinEquiv (o,0))=finProdFinEquiv (o,(0 : Fin 3)) ∧
    (graph ν sign).right (finProdFinEquiv (o,0))=finProdFinEquiv (o,(1 : Fin 3)) := by
  simp only [graph,numberedLabel,dartEnumeration_symm_pair]
  constructor <;> rfl

theorem graph_cycle {O : Nat} (ν : Equiv.Perm (Fin O)) (sign : Fin O → Bool) (o : Fin O) :
    (graph ν sign).left (finProdFinEquiv (o,1))=finProdFinEquiv (o,(1 : Fin 3)) ∧
    (graph ν sign).right (finProdFinEquiv (o,1))=finProdFinEquiv (ν o,(0 : Fin 3)) := by
  simp only [graph,numberedLabel,dartEnumeration_symm_pair]
  constructor <;> rfl

theorem graph_literal {O : Nat} (ν : Equiv.Perm (Fin O)) (sign : Fin O → Bool) (o : Fin O) :
    (graph ν sign).left (finProdFinEquiv (o,2))=
      finProdFinEquiv (o,(if sign o then 0 else 1 : Fin 3)) ∧
    (graph ν sign).right (finProdFinEquiv (o,2))=finProdFinEquiv (o,(2 : Fin 3)) := by
  simp only [graph,numberedLabel,dartEnumeration_symm_pair]
  constructor <;> rfl

#print axioms ribbon
#print axioms graph_pair
#print axioms graph_cycle
#print axioms graph_literal
end SourceCountingReduction.CNFVariableRibbon
