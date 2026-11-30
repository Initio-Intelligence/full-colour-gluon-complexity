import GluonHardness.RibbonEdgeDeletion
import GluonHardness.SubdivisionGraphRibbon

/-! The actual retained-edge graph, with unused vertices omitted. -/
noncomputable section
namespace RibbonEdgeDeletion
open VariableSubdivision SubdivisionInterpolation CoalitionRibbonSplice
variable {v e : Nat} {g : EdgeList v e}

def activeVertices (R : GraphRibbon g) (A : Finset (Fin e)) : Finset (Fin v) :=
  (selectedDarts A).image R.label

def retainedLabel (R : GraphRibbon g) (A : Finset (Fin e)) (d : selectedDarts A) : activeVertices R A :=
  ⟨R.label d.val,Finset.mem_image.mpr ⟨d.val,d.property,rfl⟩⟩

def vertexIndex (R : GraphRibbon g) (A : Finset (Fin e)) :
    activeVertices R A ≃ Fin (activeVertices R A).card :=
  (Fintype.equivFin _).trans (finCongr (Fintype.card_coe _))

def label (R : GraphRibbon g) (A : Finset (Fin e)) (d : Color.MedialNetwork.Dart A.card) :
    Fin (activeVertices R A).card := vertexIndex R A (retainedLabel R A ((enumeration A).symm d))

def graph (R : GraphRibbon g) (A : Finset (Fin e)) : EdgeList (activeVertices R A).card A.card where
  left i := label R A (i,0)
  right i := label R A (i,1)

theorem label_surjective (R : GraphRibbon g) (A : Finset (Fin e)) : Function.Surjective (label R A) := by
  intro y
  let z := (vertexIndex R A).symm y
  obtain ⟨d,hd,he⟩ := Finset.mem_image.mp z.property
  refine ⟨enumeration A ⟨d,hd⟩,?_⟩
  unfold label
  rw [Equiv.symm_apply_apply]
  have hz : retainedLabel R A ⟨d,hd⟩=z := Subtype.ext he
  rw [hz]
  exact (vertexIndex R A).apply_symm_apply y

theorem label_sameCycle (R : GraphRibbon g) (A : Finset (Fin e)) (d f : Color.MedialNetwork.Dart A.card) :
    (rotation R.rotation A).SameCycle d f ↔ label R A d=label R A f := by
  have ht := sameCycle_transport (enumeration A) (rawRotation R.rotation A) (rotation R.rotation A)
    (enumeration_rotation R.rotation A) ((enumeration A).symm d) ((enumeration A).symm f)
  simp only [Equiv.apply_symm_apply] at ht
  rw [← ht]
  change (PermutationFirstReturn.restrict R.rotation (selectedDarts A)).SameCycle _ _ ↔ _
  rw [PermutationFirstReturn.sameCycle_iff,R.sameCycle]
  constructor
  · intro he
    exact congrArg (vertexIndex R A) (Subtype.ext he)
  · intro he
    exact congrArg Subtype.val ((vertexIndex R A).injective he)

/-- Endpoint identity with the original graph, not merely an abstract cycle count. -/
theorem left_original (R : GraphRibbon g) (A : Finset (Fin e)) (i : Fin A.card) :
    ((vertexIndex R A).symm ((graph R A).left i)).val=g.left ((edgeIndex A).symm i).val := by
  change ((vertexIndex R A).symm (vertexIndex R A (retainedLabel R A ((enumeration A).symm (i,0))))).val=_
  rw [Equiv.symm_apply_apply]
  exact R.left _

theorem right_original (R : GraphRibbon g) (A : Finset (Fin e)) (i : Fin A.card) :
    ((vertexIndex R A).symm ((graph R A).right i)).val=g.right ((edgeIndex A).symm i).val := by
  change ((vertexIndex R A).symm (vertexIndex R A (retainedLabel R A ((enumeration A).symm (i,1))))).val=_
  rw [Equiv.symm_apply_apply]
  exact R.right _

def graphRibbon (R : GraphRibbon g) (A : Finset (Fin e)) : GraphRibbon (graph R A) where
  rotation := rotation R.rotation A
  label := label R A
  surjective := label_surjective R A
  sameCycle := label_sameCycle R A
  left _ := rfl
  right _ := rfl
  euler := genus_zero R.rotation A R.euler

#print axioms graphRibbon
#print axioms left_original
#print axioms right_original
end RibbonEdgeDeletion
