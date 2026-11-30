import GluonHardness.CubicRegularizerRibbonEncoded
import GluonHardness.EncodedRegularizerRotation

/-! Explicitly anchored literal attachment, for a computed rotation table. -/
noncomputable section
namespace SourceCountingReduction.CubicRegularizerRibbon
open Color.MedialNetwork VariableSubdivision SubdivisionInterpolation
open EncodedCNFIndependent EncodedISRegularizer ISRegularizerSemantics

def appendRibbonAt (N : Nat) (es : List Edge) (h : Valid N es)
    (R : GraphRibbon (listedGraph N es h)) (v : Fin N)
    (a : Dart es.length) (ha : R.label a=v) :
    GraphRibbon (listedGraph (N+5) (appendEdges N es v.val) (append_valid N es h v)) := by
  apply GraphRibbonTransport.transportEdges (ribbon R a) (Equiv.refl _)
    (appendIndex N es v.val) (fun _ => false)
  · intro i
    obtain ⟨j,rfl⟩ := (appendIndex N es v.val).symm.surjective i
    simp only [Equiv.apply_symm_apply,Bool.false_eq_true,ite_false,Equiv.refl_apply]
    refine Fin.addCases ?_ ?_ j
    · intro k
      apply Fin.ext
      rw [graph_old_left]
      change (es.get k).1=((appendEdges N es v.val).get ((appendIndex N es v.val).symm (Fin.castAdd 8 k))).1
      rw [append_get_old]
    · intro k
      apply Fin.ext
      rw [graph_new_left_val,ha]
      change ((gadgetEdges N v.val 0).getD k.val (0,0)).1=
        ((appendEdges N es v.val).get ((appendIndex N es v.val).symm (Fin.natAdd es.length k))).1
      rw [append_get_new]
  · intro i
    obtain ⟨j,rfl⟩ := (appendIndex N es v.val).symm.surjective i
    simp only [Equiv.apply_symm_apply,Bool.false_eq_true,ite_false,Equiv.refl_apply]
    refine Fin.addCases ?_ ?_ j
    · intro k
      apply Fin.ext
      rw [graph_old_right]
      change (es.get k).2=((appendEdges N es v.val).get ((appendIndex N es v.val).symm (Fin.castAdd 8 k))).2
      rw [append_get_old]
    · intro k
      apply Fin.ext
      rw [graph_new_right_val,ha]
      change ((gadgetEdges N v.val 0).getD k.val (0,0)).2=
        ((appendEdges N es v.val).get ((appendIndex N es v.val).symm (Fin.natAdd es.length k))).2
      rw [append_get_new]


#print axioms appendRibbonAt
end SourceCountingReduction.CubicRegularizerRibbon
