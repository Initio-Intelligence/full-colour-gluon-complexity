import GluonHardness.CNFOrderedRibbonComponents
import GluonHardness.SubdivisionGraphRibbon

/-! The auxiliary signed variable/clause-cycle graph as a literal numbered edge list.
The third edge is oriented from its Boolean endpoint to its clause attachment;
the encoded CNF compiler uses the reverse orientation for that undirected edge. -/
noncomputable section
namespace SourceCountingReduction.CNFOrderedRibbon
open CoalitionRibbonCertificates CoalitionRibbonSplice CombinatorialMap.EdgeInsertion
open Color.MedialNetwork Color.RibbonEuler SubdivisionInterpolation VariableSubdivision

def dartEnumeration (O : Nat) : Darts O ≃ Dart (O*4) :=
  (localSplit O 4).trans (Equiv.prodCongr finProdFinEquiv (Equiv.refl _))

def standardRotation {O : Nat} (ν θ : Equiv.Perm (Fin O)) (sign : Fin O → Bool) :
    Equiv.Perm (Dart (O*4)) :=
  ((dartEnumeration O).symm.trans (rotation ν θ sign)).trans (dartEnumeration O)

theorem dartEnumeration_flip {O : Nat} (d : Darts O) :
    dartEnumeration O (flip d)=edgeSwitch (fun _ => true) (dartEnumeration O d) := by
  rcases d with ⟨o,i⟩
  fin_cases i <;> rfl

theorem dartEnumeration_rotation {O : Nat} (ν θ : Equiv.Perm (Fin O)) (sign : Fin O → Bool)
    (d : Darts O) :
    dartEnumeration O (rotation ν θ sign d)=standardRotation ν θ sign (dartEnumeration O d) := by
  simp [standardRotation]

theorem dartEnumeration_boundary {O : Nat} (ν θ : Equiv.Perm (Fin O)) (sign : Fin O → Bool)
    (d : Darts O) : dartEnumeration O (boundary ν θ sign d)=
      boundaryPermutation (standardRotation ν θ sign) (selected Finset.univ) (dartEnumeration O d) := by
  change dartEnumeration O ((rotation ν θ sign).symm (flip d))=
    dartEnumeration O ((rotation ν θ sign).symm ((dartEnumeration O).symm
      (edgeSwitch (selected Finset.univ) (dartEnumeration O d))))
  rw [edgeSwitch_full,←dartEnumeration_flip,Equiv.symm_apply_apply]

theorem dartEnumeration_symm_pair {O : Nat} (o : Fin O) (j : Fin 4) (s : Fin 2) :
    (dartEnumeration O).symm (finProdFinEquiv (o,j),s)=(o,finProdFinEquiv (j,s)) := by
  change (localSplit O 4).symm ((finProdFinEquiv).symm (finProdFinEquiv (o,j)),s)=_
  rw [Equiv.symm_apply_apply]
  rfl

def numberedLabel {O : Nat} (ν θ : Equiv.Perm (Fin O)) (sign : Fin O → Bool)
    (d : Dart (O*4)) : Fin (O*3) :=
  finProdFinEquiv (vertexLabel ν θ sign ((dartEnumeration O).symm d))

def graph {O : Nat} (ν θ : Equiv.Perm (Fin O)) (sign : Fin O → Bool) : EdgeList (O*3) (O*4) where
  left e := numberedLabel ν θ sign (e,0)
  right e := numberedLabel ν θ sign (e,1)

theorem numberedLabel_surjective {O : Nat} (ν θ : Equiv.Perm (Fin O)) (sign : Fin O → Bool) :
    Function.Surjective (numberedLabel ν θ sign) := by
  intro v
  refine ⟨dartEnumeration O (vertexRep (finProdFinEquiv.symm v)),?_⟩
  simp only [numberedLabel,Equiv.symm_apply_apply,vertex_rep,Equiv.apply_symm_apply]

theorem numberedLabel_sameCycle {O : Nat} (ν θ : Equiv.Perm (Fin O)) (sign : Fin O → Bool)
    (d f : Dart (O*4)) :
    (standardRotation ν θ sign).SameCycle d f ↔ numberedLabel ν θ sign d=numberedLabel ν θ sign f := by
  obtain ⟨d,rfl⟩ := (dartEnumeration O).surjective d
  obtain ⟨f,rfl⟩ := (dartEnumeration O).surjective f
  rw [←sameCycle_transport (dartEnumeration O) (rotation ν θ sign) (standardRotation ν θ sign)
    (dartEnumeration_rotation ν θ sign)]
  simp only [numberedLabel,Equiv.symm_apply_apply]
  exact sameCycle_iff_label (rotation ν θ sign) (fun d => finProdFinEquiv (vertexLabel ν θ sign d))
    (fun i => vertexRep (finProdFinEquiv.symm i)) vertexDistance
    (fun i => by rw [vertex_rep,Equiv.apply_symm_apply])
    (fun d => by rw [vertex_step])
    (fun d => by rw [Equiv.symm_apply_apply,vertex_reach]) d f

theorem standard_genus_zero {O : Nat} (ν θ : Equiv.Perm (Fin O)) (sign : Fin O → Bool)
    (hsource : (orbitCount ν : Int)+orbitCount θ-O+orbitCount (ClauseRibbon.face ν θ)=
      2*Fintype.card (PairComponents ν θ)) :
    (vertexCycleCount (standardRotation ν θ sign) : Int)-(O*4)+
      boundaryCycleCount (standardRotation ν θ sign) (selected Finset.univ)=
      2*Color.RibbonEuler.componentCount (standardRotation ν θ sign) Finset.univ := by
  have hv := Fintype.card_congr (cycleTransport (dartEnumeration O)
    (rotation ν θ sign) (standardRotation ν θ sign) (dartEnumeration_rotation ν θ sign))
  have hf := Fintype.card_congr (cycleTransport (dartEnumeration O)
    (boundary ν θ sign) (boundaryPermutation (standardRotation ν θ sign) (selected Finset.univ))
    (dartEnumeration_boundary ν θ sign))
  have hc := Fintype.card_congr ((pairTransport (dartEnumeration O)
    (rotation ν θ sign) flip (standardRotation ν θ sign) (edgeSwitch (fun _ => true))
    (dartEnumeration_rotation ν θ sign) dartEnumeration_flip).trans
      (standardComponents (standardRotation ν θ sign)))
  change orbitCount (rotation ν θ sign)=vertexCycleCount (standardRotation ν θ sign) at hv
  change orbitCount (boundary ν θ sign)=
    boundaryCycleCount (standardRotation ν θ sign) (selected Finset.univ) at hf
  change Fintype.card (PairComponents (rotation ν θ sign) flip)=
    Color.RibbonEuler.componentCount (standardRotation ν θ sign) Finset.univ at hc
  rw [←hv,←hf,←hc]
  simpa only [mul_comm] using genus_zero ν θ sign hsource

def ribbon {O : Nat} (ν θ : Equiv.Perm (Fin O)) (sign : Fin O → Bool)
    (hsource : (orbitCount ν : Int)+orbitCount θ-O+orbitCount (ClauseRibbon.face ν θ)=
      2*Fintype.card (PairComponents ν θ)) : GraphRibbon (graph ν θ sign) where
  rotation := standardRotation ν θ sign
  label := numberedLabel ν θ sign
  surjective := numberedLabel_surjective ν θ sign
  sameCycle := numberedLabel_sameCycle ν θ sign
  left _ := rfl
  right _ := rfl
  euler := standard_genus_zero ν θ sign hsource

theorem graph_pair {O : Nat} (ν θ : Equiv.Perm (Fin O)) (sign : Fin O → Bool) (o : Fin O) :
    (graph ν θ sign).left (finProdFinEquiv (o,0))=finProdFinEquiv (o,(0 : Fin 3)) ∧
    (graph ν θ sign).right (finProdFinEquiv (o,0))=finProdFinEquiv (o,(1 : Fin 3)) := by
  simp only [graph,numberedLabel,dartEnumeration_symm_pair]
  constructor <;> rfl

theorem graph_cycle {O : Nat} (ν θ : Equiv.Perm (Fin O)) (sign : Fin O → Bool) (o : Fin O) :
    (graph ν θ sign).left (finProdFinEquiv (o,1))=finProdFinEquiv (o,(1 : Fin 3)) ∧
    (graph ν θ sign).right (finProdFinEquiv (o,1))=finProdFinEquiv (ν o,(0 : Fin 3)) := by
  simp only [graph,numberedLabel,dartEnumeration_symm_pair]
  constructor <;> rfl

theorem graph_literal {O : Nat} (ν θ : Equiv.Perm (Fin O)) (sign : Fin O → Bool) (o : Fin O) :
    (graph ν θ sign).left (finProdFinEquiv (o,2))=
      finProdFinEquiv (o,(if sign o then 0 else 1 : Fin 3)) ∧
    (graph ν θ sign).right (finProdFinEquiv (o,2))=finProdFinEquiv (o,(2 : Fin 3)) := by
  simp only [graph,numberedLabel,dartEnumeration_symm_pair]
  constructor <;> rfl

theorem graph_clause {O : Nat} (ν θ : Equiv.Perm (Fin O)) (sign : Fin O → Bool) (o : Fin O) :
    (graph ν θ sign).left (finProdFinEquiv (o,3))=finProdFinEquiv (o,(2 : Fin 3)) ∧
    (graph ν θ sign).right (finProdFinEquiv (o,3))=finProdFinEquiv (θ o,(2 : Fin 3)) := by
  simp only [graph,numberedLabel,dartEnumeration_symm_pair]
  constructor <;> rfl

#print axioms graph_clause
#print axioms ribbon
#print axioms graph_pair
#print axioms graph_cycle
#print axioms graph_literal
end SourceCountingReduction.CNFOrderedRibbon
