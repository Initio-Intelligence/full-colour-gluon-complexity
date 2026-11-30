import GluonHardness.GraphRibbonTransport
import GluonHardness.SubdivisionSuppression

/-! Transfer a ribbon using actual dart and coordinate identities. Injective
coordinates identify vertices; explicit target incidence excludes unrepresented
isolated vertices. No target Euler or target rotation is assumed. -/
noncomputable section
namespace VariableSubdivision.GraphRibbonCoordinates
open SubdivisionInterpolation Color.MedialNetwork Suppression

variable {v e w f : Nat} {g : EdgeList v e} {h : EdgeList w f}

def pulledGraph (R : GraphRibbon g) (darts : Dart f ≃ Dart e) : EdgeList v f where
  left i := R.label (darts (i,0))
  right i := R.label (darts (i,1))

def ribbon {α : Type*} (R : GraphRibbon g) (darts : Dart f ≃ Dart e)
    (hflip : ∀d,darts (edgeSwitch (fun _=>true) d)=
      edgeSwitch (fun _=>true) (darts d))
    (p : Fin v → α) (q : Fin w → α) (hp : Function.Injective p) (hq : Function.Injective q)
    (hl : ∀i,p (R.label (darts (i,0)))=q (h.left i))
    (hr : ∀i,p (R.label (darts (i,1)))=q (h.right i))
    (hi : Function.Surjective (sourceLabel h)) : GraphRibbon h := by
  let S : GraphRibbon (pulledGraph R darts) :=
    GraphRibbonTransport.transport R (Equiv.refl _) darts hflip (fun _=>rfl) (fun _=>rfl)
  have hcoord (d : Dart f) : p (S.label d)=q (sourceLabel h d) := by
    rcases d with ⟨i,s⟩
    fin_cases s
    · exact hl i
    · exact hr i
  exact {
    rotation := S.rotation
    label := sourceLabel h
    surjective := hi
    sameCycle := fun a b=>by rw [S.sameCycle,←hp.eq_iff,hcoord,hcoord,hq.eq_iff]
    left := fun i=>by simp [sourceLabel]
    right := fun i=>by simp [sourceLabel]
    euler := S.euler }

theorem subdivision_incident {n : Fin e → Nat} (hi : Function.Surjective (sourceLabel g)) :
    Function.Surjective (sourceLabel (graph g n)) := by
  intro z
  obtain ⟨z,rfl⟩ := (vertexEnumeration n).surjective z
  cases z with
  | inl z =>
    obtain ⟨⟨i,s⟩,hs⟩ := hi z
    fin_cases s
    · refine ⟨(edgeEnumeration n ⟨i,0⟩,0),?_⟩
      change vertexEnumeration n (left g n ((edgeEnumeration n).symm (edgeEnumeration n ⟨i,0⟩)))=_
      rw [Equiv.symm_apply_apply]
      simpa [sourceLabel,left] using congrArg (fun z=>vertexEnumeration n (.inl z)) hs
    · refine ⟨(edgeEnumeration n ⟨i,Fin.last (n i)⟩,1),?_⟩
      change vertexEnumeration n (right g n ((edgeEnumeration n).symm (edgeEnumeration n ⟨i,Fin.last (n i)⟩)))=_
      rw [Equiv.symm_apply_apply]
      simpa [sourceLabel,right] using congrArg (fun z=>vertexEnumeration n (.inl z)) hs
  | inr z =>
    rcases z with ⟨i,j⟩
    refine ⟨(edgeEnumeration n ⟨i,j.succ⟩,0),?_⟩
    change vertexEnumeration n (left g n ((edgeEnumeration n).symm (edgeEnumeration n ⟨i,j.succ⟩)))=_
    rw [Equiv.symm_apply_apply]
    exact congrArg (vertexEnumeration n) (position_internal g n i j)

#print axioms ribbon
#print axioms subdivision_incident
end VariableSubdivision.GraphRibbonCoordinates
