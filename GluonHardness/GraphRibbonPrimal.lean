import GluonHardness.CoalitionSubdivision
import GluonHardness.MedialChromatic

/-! A realized edge list and the rotation-derived primal graph have the same
proper colorings, by an explicit equivalence of their vertex sets. -/
noncomputable section
namespace VariableSubdivision
open SubdivisionInterpolation

/-- Primal vertex-cycle enumeration followed by the graph's actual labels. -/
def primalVertexEquiv {v e : Nat} {g : EdgeList v e} (R : GraphRibbon g) :
    Fin (Color.MedialChromatic.vertexCount R.rotation) ≃ Fin v :=
  (Color.MedialChromatic.vertexEnumeration R.rotation).symm.trans (oldVertexEquiv R)

@[simp] theorem primalVertexEquiv_dart {v e : Nat} {g : EdgeList v e} (R : GraphRibbon g)
    (d : Color.MedialNetwork.Dart e) :
    primalVertexEquiv R (Color.MedialChromatic.vertexOf R.rotation d)=R.label d := by
  simp [primalVertexEquiv,Color.MedialChromatic.vertexOf]
  rfl

theorem primalVertexEquiv_left {v e : Nat} {g : EdgeList v e} (R : GraphRibbon g) (i : Fin e) :
    primalVertexEquiv R ((Color.MedialChromatic.primalGraph R.rotation).left i)=g.left i := by
  exact (primalVertexEquiv_dart R (i,0)).trans (R.left i)
theorem primalVertexEquiv_right {v e : Nat} {g : EdgeList v e} (R : GraphRibbon g) (i : Fin e) :
    primalVertexEquiv R ((Color.MedialChromatic.primalGraph R.rotation).right i)=g.right i := by
  exact (primalVertexEquiv_dart R (i,1)).trans (R.right i)

def primalColoringEquiv {v e : Nat} {g : EdgeList v e} (R : GraphRibbon g) :
    ProperColorings g ≃ ProperColorings (Color.MedialChromatic.primalGraph R.rotation) where
  toFun c := ⟨fun v => c.val (primalVertexEquiv R v),by
    intro i
    change c.val (primalVertexEquiv R ((Color.MedialChromatic.primalGraph R.rotation).left i))≠
      c.val (primalVertexEquiv R ((Color.MedialChromatic.primalGraph R.rotation).right i))
    rw [primalVertexEquiv_left,primalVertexEquiv_right]
    exact c.property i⟩
  invFun c := ⟨fun v => c.val ((primalVertexEquiv R).symm v),by
    intro i
    change c.val ((primalVertexEquiv R).symm (g.left i))≠c.val ((primalVertexEquiv R).symm (g.right i))
    rw [← primalVertexEquiv_left R i,← primalVertexEquiv_right R i,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    exact c.property i⟩
  left_inv c := by apply Subtype.ext; funext x; exact congrArg c.val (Equiv.apply_symm_apply _ x)
  right_inv c := by apply Subtype.ext; funext x; exact congrArg c.val (Equiv.symm_apply_apply _ x)

theorem primal_count {v e : Nat} {g : EdgeList v e} (R : GraphRibbon g) :
    properColoringCount (Color.MedialChromatic.primalGraph R.rotation)=properColoringCount g :=
  (Fintype.card_congr (primalColoringEquiv R)).symm

end VariableSubdivision
namespace CoalitionSubdivision
open SubdivisionInterpolation CoalitionRibbonSplice

theorem query_primal_count {N M : Nat} (ι : Incidence N M) (C : Int) (hsource : SourceGenusZero ι)
    (B j : Nat) (hB : 1≤B) (hj : 1≤j) :
    properColoringCount (Color.MedialChromatic.primalGraph (queryRibbon ι C hsource B j).rotation)=
      ClassedSubdivision.count
        (CoalitionWeightClasses.graph (left ι) (right ι) (leftPort ι) (rightPort ι) C)
        (CoalitionWeightClasses.classes (left ι) (right ι) (leftPort ι) (rightPort ι) C) B j := by
  rw [VariableSubdivision.primal_count]
  exact query_count ι C B j hB hj

#print axioms VariableSubdivision.primalColoringEquiv
#print axioms VariableSubdivision.primal_count
#print axioms query_primal_count
end CoalitionSubdivision
