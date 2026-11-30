import GluonHardness.DrawingUnitRoutes

/-! Exact geometric labels for the vertices of the unit subdivision: one label
for each declared source vertex and one for each internal route position.
Injectivity is proved from the supplied drawing, including parallel edges.
Isolated source vertices are kept; later restriction to selected grid edges
must account for their absence explicitly. -/
namespace SourceCountingReduction.DrawingSubdivisionVertices
open Cslib.Complexity Cslib.Orthogonal Cslib.Complexity.SAT.ExactOne DrawingUnitRoutes

abbrev Internal (G : Graph) (d : Graph.OrthogonalDrawing) (i : Fin G.2.length) :=
  {k : Fin (route G d i.val).length // 0 < k.val ∧ k.val + 1 < (route G d i.val).length}

abbrev Vertex (G : Graph) (d : Graph.OrthogonalDrawing) :=
  Fin G.1.length ⊕ (Σ i : Fin G.2.length, Internal G d i)

def point (G : Graph) (d : Graph.OrthogonalDrawing) : Vertex G d → Point
  | .inl v => Graph.drawingPosition G d G.1[v.val]
  | .inr ⟨i, k⟩ => (route G d i.val)[k.val.val]

theorem point_injective {G : Graph} {d : Graph.OrthogonalDrawing}
    (hd : Graph.IsPlanarOrthogonalDrawing G d) : Function.Injective (point G d) := by
  rintro (v | ⟨i, k⟩) (w | ⟨j, l⟩) he
  · have hvw := drawingPosition_injOn hd (List.getElem_mem v.isLt)
      (List.getElem_mem w.isLt) he
    have h : v = w := Fin.ext (hd.labelsNodup.getElem_inj_iff.mp hvw)
    exact congrArg Sum.inl h
  · exact False.elim (interior_not_vertex hd j.isLt l.val l.property.1 l.property.2
      (List.getElem_mem v.isLt) he.symm)
  · exact False.elim (interior_not_vertex hd i.isLt k.val k.property.1 k.property.2
      (List.getElem_mem w.isLt) he)
  · have h := interior_position_unique hd i.isLt j.isLt k.val l.val
      k.property.1 k.property.2 he
    have hij : i = j := Fin.ext h.1
    subst j
    have hkl : k = l := Subtype.ext (Fin.ext h.2)
    subst l
    rfl

/-- The range includes each internal point exactly once, with no collision
with source vertices; it is an actual equivalence, not a cardinality premise. -/
noncomputable def vertexEquiv {G : Graph} {d : Graph.OrthogonalDrawing}
    (hd : Graph.IsPlanarOrthogonalDrawing G d) :
    Vertex G d ≃ Set.range (point G d) := Equiv.ofInjective _ (point_injective hd)

theorem source_mem_range {G : Graph} {d : Graph.OrthogonalDrawing}
    {v : Nat} (hv : v ∈ G.1) : Graph.drawingPosition G d v ∈ Set.range (point G d) := by
  refine ⟨.inl ⟨G.1.idxOf v, List.idxOf_lt_length_of_mem hv⟩, ?_⟩
  simp [point, List.getElem_idxOf]

/-- Every unit-route point has one of the subdivision labels, including the
two endpoint cases where different routes may legitimately meet. -/
theorem route_mem_range {G : Graph} {d : Graph.OrthogonalDrawing}
    (hd : Graph.IsPlanarOrthogonalDrawing G d) {i : Nat} (hi : i < G.2.length)
    {p : Point} (hp : p ∈ route G d i) : p ∈ Set.range (point G d) := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp
  have hdecl := hd.endpointsDeclared _ (List.getElem_mem hi)
  have he := route_endpoints hd hi
  by_cases hzero : k = 0
  · subst k
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hk, Option.some.injEq] at he
    rw [he.1]
    simpa only [sourceStart, List.getD_eq_getElem _ _ hi] using source_mem_range (d := d) hdecl.2
  · by_cases hlast : k + 1 = (route G d i).length
    · have hpos : 0 < (route G d i).length := by omega
      have hidx : (route G d i).length - 1 < (route G d i).length := by omega
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hidx, Option.some.injEq] at he
      have hkl : k = (route G d i).length - 1 := by omega
      have hp : (route G d i)[k] = sourceFinish G d i := by simpa only [hkl] using he.2
      rw [hp]
      simpa only [sourceFinish, List.getD_eq_getElem _ _ hi] using source_mem_range (d := d) hdecl.1
    · exact ⟨.inr ⟨⟨i, hi⟩, ⟨⟨k, hk⟩, by dsimp; omega, by dsimp; omega⟩⟩, rfl⟩

/-- The finite subdivision vertices are exactly the declared vertices together
with the lattice points used by the actual routes. This keeps isolated vertices
visible rather than silently assuming every declared vertex lies on an edge. -/
theorem mem_range_iff {G : Graph} {d : Graph.OrthogonalDrawing}
    (hd : Graph.IsPlanarOrthogonalDrawing G d) (p : Point) :
    p ∈ Set.range (point G d) ↔
      (∃ v ∈ G.1, Graph.drawingPosition G d v = p) ∨
        ∃ i, i < G.2.length ∧ p ∈ route G d i := by
  constructor
  · rintro ⟨v, rfl⟩
    rcases v with v | ⟨i, k⟩
    · exact Or.inl ⟨G.1[v.val], List.getElem_mem v.isLt, rfl⟩
    · exact Or.inr ⟨i.val, i.isLt, List.getElem_mem k.val.isLt⟩
  · rintro (⟨v, hv, rfl⟩ | ⟨i, hi, hp⟩)
    · exact source_mem_range hv
    · exact route_mem_range hd hi hp

#print axioms point_injective
#print axioms vertexEquiv
#print axioms route_mem_range
#print axioms mem_range_iff
end SourceCountingReduction.DrawingSubdivisionVertices
