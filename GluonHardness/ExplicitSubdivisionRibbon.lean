import GluonHardness.EncodedSubdivisionRotation
import GluonHardness.GraphRibbonPrimal

/-! A ribbon and proper-coloring interpretation for the executable enumeration. -/
noncomputable section
namespace EncodedSubdivisionEnumeration
open VariableSubdivision SubdivisionInterpolation Color.MedialNetwork Color.RibbonEuler
open CombinatorialMap.EdgeInsertion CoalitionRibbonSplice

def dartEquiv {e : Nat} (n : Fin e → Nat) : RawDart n ≃ Dart (∑ i : Fin e,(n i+1)) :=
  Equiv.prodCongr (edgeEquiv n) (Equiv.refl _)
def explicitRotation {e : Nat} (σ : Equiv.Perm (Dart e)) (n : Fin e → Nat) :
    Equiv.Perm (Dart (∑ i : Fin e,(n i+1))) :=
  ((dartEquiv n).symm.trans (rawRotation σ n)).trans (dartEquiv n)

theorem rotation_commutes {e : Nat} (σ : Equiv.Perm (Dart e)) (n : Fin e → Nat) (d : RawDart n) :
    dartEquiv n (rawRotation σ n d)=explicitRotation σ n (dartEquiv n d) := by simp [explicitRotation]
theorem flip_commutes {e : Nat} (n : Fin e → Nat) (d : RawDart n) :
    dartEquiv n (rawFlip n d)=edgeSwitch (fun _ => true) (dartEquiv n d) := rfl
theorem boundary_commutes {e : Nat} (σ : Equiv.Perm (Dart e)) (n : Fin e → Nat) (d : RawDart n) :
    dartEquiv n (rawBoundary σ n d)=
      boundaryPermutation (explicitRotation σ n) (selected Finset.univ) (dartEquiv n d) := by
  change dartEquiv n ((rawRotation σ n).symm (rawFlip n d))=
    dartEquiv n ((rawRotation σ n).symm ((dartEquiv n).symm
      (edgeSwitch (selected Finset.univ) (dartEquiv n d))))
  rw [edgeSwitch_full,← flip_commutes,Equiv.symm_apply_apply]

theorem explicit_euler {e : Nat} (σ : Equiv.Perm (Dart e)) (n : Fin e → Nat)
    (hsource : (vertexCycleCount σ : Int)-e+boundaryCycleCount σ (selected Finset.univ)=
      2*Color.RibbonEuler.componentCount σ Finset.univ) :
    (vertexCycleCount (explicitRotation σ n) : Int)-(∑ i : Fin e,(n i+1))+
      boundaryCycleCount (explicitRotation σ n) (selected Finset.univ)=
      2*Color.RibbonEuler.componentCount (explicitRotation σ n) Finset.univ := by
  have hv : vertexCycleCount (explicitRotation σ n)=orbitCount (rawRotation σ n) :=
    (Fintype.card_congr (cycleTransport (dartEquiv n) _ _ (rotation_commutes σ n))).symm
  have hf : boundaryCycleCount (explicitRotation σ n) (selected Finset.univ)=orbitCount (rawBoundary σ n) :=
    (Fintype.card_congr (cycleTransport (dartEquiv n) _ _ (boundary_commutes σ n))).symm
  have hk : Color.RibbonEuler.componentCount (explicitRotation σ n) Finset.univ=Fintype.card (RawComponents σ n) :=
    (Fintype.card_congr ((pairTransport (dartEquiv n) (rawRotation σ n) (rawFlip n)
      (explicitRotation σ n) (edgeSwitch (fun _ => true)) (rotation_commutes σ n) (flip_commutes n)).trans
        (standardComponents (explicitRotation σ n)))).symm
  have he := VariableSubdivision.genus_zero σ n hsource
  rw [VariableSubdivision.standard_vertex_count,VariableSubdivision.standard_face_count,
    VariableSubdivision.standard_component_count,VariableSubdivision.edge_count] at he
  rw [hv,hf,hk]
  exact he

def explicitLabel {v e : Nat} {g : EdgeList v e} (R : GraphRibbon g) (n : Fin e → Nat)
    (d : Dart (∑ i : Fin e,(n i+1))) : Fin (v+∑ i : Fin e,n i) :=
  vertexEquiv n (rawGraphLabel R n ((dartEquiv n).symm d))

def explicitRibbon {v e : Nat} {g : EdgeList v e} (R : GraphRibbon g) (n : Fin e → Nat) :
    GraphRibbon (explicitGraph g n) where
  rotation := explicitRotation R.rotation n
  label := explicitLabel R n
  surjective := (vertexEquiv n).surjective.comp
    ((rawGraphLabel_surjective R n).comp (dartEquiv n).symm.surjective)
  sameCycle d f := by
    obtain ⟨d,rfl⟩ := (dartEquiv n).surjective d
    obtain ⟨f,rfl⟩ := (dartEquiv n).surjective f
    rw [← sameCycle_transport (dartEquiv n) (rawRotation R.rotation n)
      (explicitRotation R.rotation n) (rotation_commutes R.rotation n),rawGraphLabel_sameCycle R n]
    simp only [explicitLabel,Equiv.symm_apply_apply,Equiv.apply_eq_iff_eq]
  left i := by
    change vertexEquiv n (rawGraphLabel R n ((edgeEquiv n).symm i,0))=_
    rw [rawGraphLabel_left]
    rfl
  right i := by
    change vertexEquiv n (rawGraphLabel R n ((edgeEquiv n).symm i,1))=_
    rw [rawGraphLabel_right]
    rfl
  euler := explicit_euler R.rotation n R.euler

def explicitColoringEquiv {v e : Nat} (g : EdgeList v e) (n : Fin e → Nat) :
    ProperColorings (explicitGraph g n) ≃ Colorings 64 g n where
  toFun c := ⟨fun x => c.val (vertexEquiv n x),by
    intro i
    simpa only [explicitGraph,Equiv.symm_apply_apply] using c.property (edgeEquiv n i)⟩
  invFun c := ⟨fun x => c.val ((vertexEquiv n).symm x),by
    intro i
    simpa only [explicitGraph,Equiv.symm_apply_apply] using c.property ((edgeEquiv n).symm i)⟩
  left_inv c := by apply Subtype.ext; funext x; exact congrArg c.val (Equiv.apply_symm_apply _ x)
  right_inv c := by apply Subtype.ext; funext x; exact congrArg c.val (Equiv.symm_apply_apply _ x)

theorem explicit_count {v e : Nat} (g : EdgeList v e) (n : Fin e → Nat) :
    properColoringCount (explicitGraph g n)=properColoringCount (graph g n) :=
  Fintype.card_congr ((explicitColoringEquiv g n).trans (graphColoringEquiv g n).symm)

theorem explicit_primal_count {v e : Nat} {g : EdgeList v e} (R : GraphRibbon g) (n : Fin e → Nat) :
    properColoringCount (Color.MedialChromatic.primalGraph (explicitRotation R.rotation n))=
      properColoringCount (graph g n) := by
  change properColoringCount (Color.MedialChromatic.primalGraph (explicitRibbon R n).rotation)=_
  rw [VariableSubdivision.primal_count,explicit_count]

theorem rotationTable_explicit {e : Nat} (σ : Equiv.Perm (Dart e)) (n : Fin e → Nat) :
    EncodedSubdivision.rotationTable (List.ofFn n) (sourceTable σ)=
      (List.ofFn (fun i : Fin (∑ t : Fin e,(n t+1)) =>
        [dartValue (explicitRotation σ n (i,0)),dartValue (explicitRotation σ n (i,1))])).flatten := by
  rw [rotationTable_correct]
  rfl

theorem sourceTable_rows {e : Nat} (σ : Equiv.Perm (Dart e)) :
    sourceTable σ=(List.ofFn (fun i : Fin e => [dartValue (σ (i,0)),dartValue (σ (i,1))])).flatten := by
  unfold sourceTable
  rw [CoalitionRibbonSplice.ofFn_product e 2 (fun d => dartValue (σ d))]
  rfl

theorem rotationTable_as_source {e : Nat} (σ : Equiv.Perm (Dart e)) (n : Fin e → Nat) :
    EncodedSubdivision.rotationTable (List.ofFn n) (sourceTable σ)=sourceTable (explicitRotation σ n) := by
  rw [rotationTable_explicit,sourceTable_rows]

/-- The executable triple is exactly the finite edge list and full permutation
table of the explicit subdivision. No assumed correctness equation is used. -/
theorem compile_correct {v e : Nat} (g : EdgeList v e) (σ : Equiv.Perm (Dart e)) (n : Fin e → Nat) :
    EncodedSubdivision.compile (v,(edgeValues g,(List.ofFn n,sourceTable σ)))=
      (v+∑ i : Fin e,n i,(edgeValues (explicitGraph g n),sourceTable (explicitRotation σ n))) := by
  unfold EncodedSubdivision.compile
  rw [vertexCount_correct,edgeList_correct,rotationTable_as_source]
  rfl

#print axioms explicitRibbon
#print axioms explicit_primal_count
#print axioms rotationTable_explicit
#print axioms compile_correct
end EncodedSubdivisionEnumeration
