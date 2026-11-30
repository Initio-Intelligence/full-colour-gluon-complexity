import GluonHardness.EdgeColoredGadget

noncomputable section
namespace Color.ColoredMatching

abbrev EdgesOfColor {e : ℕ} (label : Fin e → Fin 3) (j : Fin 3) :=
  {edge : Fin e // label edge = j}

/-- For a graph whose port index is its edge label, each color is a perfect
matching: vertices correspond exactly to the two ends of that color's edges. -/
def vertexMatchingEquiv {v e : ℕ} (g : ClosedColorGraph.CubicGraph v e)
    (label : Fin e → Fin 3)
    (hlabel : ∀ x p, label (g.incidence (x,p)).1 = p) (j : Fin 3) :
    Fin v ≃ EdgesOfColor label j × Fin 2 where
  toFun x := (⟨(g.incidence (x,j)).1, hlabel x j⟩, (g.incidence (x,j)).2)
  invFun x := (g.incidence.symm (x.1.val,x.2)).1
  left_inv x := congrArg Prod.fst (g.incidence.symm_apply_apply (x,j))
  right_inv x := by
    let vp := g.incidence.symm (x.1.val,x.2)
    have hi : g.incidence (vp.1,vp.2) = (x.1.val,x.2) := g.incidence.apply_symm_apply _
    have hl := hlabel vp.1 vp.2
    rw [hi] at hl
    have hp : vp.2 = j := hl.symm.trans x.1.property
    have hi' : g.incidence (vp.1,j) = (x.1.val,x.2) :=
      (congrArg (fun p => g.incidence (vp.1,p)) hp).symm.trans hi
    apply Prod.ext
    · apply Subtype.ext
      change (g.incidence (vp.1,j)).1 = x.1.val
      exact congrArg Prod.fst hi'
    · change (g.incidence (vp.1,j)).2 = x.2
      exact congrArg Prod.snd hi'

theorem matching_cardinality {v e : ℕ} (g : ClosedColorGraph.CubicGraph v e)
    (label : Fin e → Fin 3)
    (hlabel : ∀ x p, label (g.incidence (x,p)).1 = p) (j : Fin 3) :
    v = 2 * Fintype.card (EdgesOfColor label j) := by
  have h := Fintype.card_congr (vertexMatchingEquiv g label hlabel j)
  simpa [Nat.mul_comm] using h

theorem vertex_count_even {v e : ℕ} (g : ClosedColorGraph.CubicGraph v e)
    (label : Fin e → Fin 3)
    (hlabel : ∀ x p, label (g.incidence (x,p)).1 = p) : Even v := by
  have h := matching_cardinality g label hlabel 0
  exact ⟨Fintype.card (EdgesOfColor label 0), by omega⟩

/-- A product over matching endpoints can be regrouped edge by edge. -/
theorem product_over_matching {v e : ℕ} {R : Type*} [CommMonoid R]
    (g : ClosedColorGraph.CubicGraph v e) (label : Fin e → Fin 3)
    (hlabel : ∀ x p, label (g.incidence (x,p)).1 = p) (j : Fin 3)
    (w : Fin v → R) :
    (∏ x : Fin v, w x) = ∏ edge : EdgesOfColor label j,
      w (g.incidence.symm (edge.val,0)).1 * w (g.incidence.symm (edge.val,1)).1 := by
  rw [← (vertexMatchingEquiv g label hlabel j).symm.prod_comp w]
  rw [Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro edge _
  rw [Fin.prod_univ_two]
  rfl

#print axioms vertexMatchingEquiv
#print axioms matching_cardinality
#print axioms vertex_count_even
#print axioms product_over_matching
end Color.ColoredMatching
