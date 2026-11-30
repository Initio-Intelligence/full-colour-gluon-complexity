import Complexity.Computability.Complexity.Problems.SAT.ExactOne.DrawingSource
import Complexity.Foundations.Geometry.Orthogonal.Neighborhood

/-! Unit-grid routes from the actual supplied drawing. The orientation is from
the second listed endpoint to the first, as in `ExactOne.sourceRoute`.
Internal grid points have a unique route and position; this is the geometric
input needed to identify the selected grid graph with a variable subdivision.
No rotation, Euler equation, or drawing-to-ribbon conclusion is assumed here. -/
namespace SourceCountingReduction.DrawingUnitRoutes
open Cslib.Complexity Cslib.Orthogonal Cslib.Complexity.SAT.ExactOne

def route (G : Graph) (d : Graph.OrthogonalDrawing) (i : Nat) : Route :=
  subdivide (sourceRoute G d i)

variable {G : Graph} {d : Graph.OrthogonalDrawing}

theorem support_route (hd : Graph.IsPlanarOrthogonalDrawing G d)
    {i : Nat} (hi : i < G.2.length) :
    support (route G d i) = support (d.2.getD i []) := by
  rw [route, support_subdivide (sourceRoute_regular hd hi).1, support_sourceRoute]

theorem route_nodup (hd : Graph.IsPlanarOrthogonalDrawing G d)
    {i : Nat} (hi : i < G.2.length) : (route G d i).Nodup :=
  subdivide_nodup (sourceRoute_regular hd hi).1 (sourceRoute_regular hd hi).2

theorem route_unit (hd : Graph.IsPlanarOrthogonalDrawing G d)
    {i : Nat} (hi : i < G.2.length) {e : Point × Point}
    (he : e ∈ (route G d i).consecutivePairs) : length e.1 e.2 = 1 :=
  subdivide_unit (sourceRoute_regular hd hi).1 he

theorem route_endpoints (hd : Graph.IsPlanarOrthogonalDrawing G d)
    {i : Nat} (hi : i < G.2.length) :
    (route G d i).head? = some (sourceStart G d i) ∧
      (route G d i).getLast? = some (sourceFinish G d i) := by
  simp only [route, subdivide_head, subdivide_last (sourceRoute_regular hd hi).1]
  exact sourceRoute_endpoints hd hi

theorem mem_route_iff (hd : Graph.IsPlanarOrthogonalDrawing G d)
    {i : Nat} (hi : i < G.2.length) (p : Point) :
    p ∈ route G d i ↔ realPoint p ∈ support (d.2.getD i []) := by
  rw [← support_route hd hi]
  exact mem_iff_realPoint_mem_support (fun e he => route_unit hd hi he) p

theorem route_bounds (hd : Graph.IsPlanarOrthogonalDrawing G d)
    {w h : Nat} (hf : Graph.drawingFits d w h) {i : Nat} (hi : i < G.2.length)
    {p : Point} (hp : p ∈ route G d i) :
    0 ≤ p.1 ∧ p.1 ≤ w ∧ 0 ≤ p.2 ∧ p.2 ≤ h := by
  have hi' : i < d.2.length := by rw [hd.edgeCount]; exact hi
  apply point_bounds_of_mem_support (hd.orthogonal i hi)
    (hf.2 _ (by simpa only [List.getD_eq_getElem _ _ hi'] using List.getElem_mem hi'))
  exact (mem_route_iff hd hi p).mp hp

theorem interior_ne_endpoints (hd : Graph.IsPlanarOrthogonalDrawing G d)
    {i : Nat} (hi : i < G.2.length) (k : Fin (route G d i).length)
    (hk0 : 0 < k.val) (hkl : k.val + 1 < (route G d i).length) :
    (route G d i)[k.val] ≠ sourceStart G d i ∧
      (route G d i)[k.val] ≠ sourceFinish G d i := by
  have hn := route_nodup hd hi
  have he := route_endpoints hd hi
  have hpos : 0 < (route G d i).length := by omega
  have hlast : (route G d i).length - 1 < (route G d i).length := by omega
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hpos, Option.some.injEq] at he
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hlast, Option.some.injEq] at he
  constructor
  · intro h
    have := hn.getElem_inj_iff.mp (h.trans he.1.symm)
    omega
  · intro h
    have := hn.getElem_inj_iff.mp (h.trans he.2.symm)
    omega

/-- An internal unit-grid point is not any declared source vertex. -/
theorem interior_not_vertex (hd : Graph.IsPlanarOrthogonalDrawing G d)
    {i : Nat} (hi : i < G.2.length) (k : Fin (route G d i).length)
    (hk0 : 0 < k.val) (hkl : k.val + 1 < (route G d i).length)
    {v : Nat} (hv : v ∈ G.1) :
    (route G d i)[k.val] ≠ Graph.drawingPosition G d v := by
  intro h
  have hp := (mem_route_iff hd hi _).mp (List.getElem_mem k.isLt)
  rw [h] at hp
  have he := hd.avoidsVertices i hi v hv hp
  have hn := interior_ne_endpoints hd hi k hk0 hkl
  rcases he with rfl | rfl
  · apply hn.2
    simpa only [sourceFinish, List.getD_eq_getElem _ _ hi] using h
  · apply hn.1
    simpa only [sourceStart, List.getD_eq_getElem _ _ hi] using h

/-- Internal points cannot belong to two different source routes. -/
theorem interior_route_unique (hd : Graph.IsPlanarOrthogonalDrawing G d)
    {i j : Nat} (hi : i < G.2.length) (hj : j < G.2.length)
    (k : Fin (route G d i).length)
    (hk0 : 0 < k.val) (hkl : k.val + 1 < (route G d i).length)
    (hp : (route G d i)[k.val] ∈ route G d j) : i = j := by
  by_contra hij
  obtain ⟨v, hv, _, _, he⟩ := hd.contacts i hi j hj hij _
    ((mem_route_iff hd hi _).mp (List.getElem_mem k.isLt))
    ((mem_route_iff hd hj _).mp hp)
  exact interior_not_vertex hd hi k hk0 hkl hv (realPoint_injective he)

/-- The actual lattice point determines both its route and its position. -/
theorem interior_position_unique (hd : Graph.IsPlanarOrthogonalDrawing G d)
    {i j : Nat} (hi : i < G.2.length) (hj : j < G.2.length)
    (k : Fin (route G d i).length) (l : Fin (route G d j).length)
    (hk0 : 0 < k.val) (hkl : k.val + 1 < (route G d i).length)
    (hp : (route G d i)[k.val] = (route G d j)[l.val]) :
    i = j ∧ k.val = l.val := by
  have hij := interior_route_unique hd hi hj k hk0 hkl (hp ▸ List.getElem_mem l.isLt)
  subst j
  exact ⟨rfl, (route_nodup hd hi).getElem_inj_iff.mp hp⟩

/-- Even a one-step edge directly joining source vertices cannot be shared by
two routes, in either orientation. The nonintegral interior point is essential:
checking only lattice-point intersections would not exclude this case. -/
theorem segment_route_unique (hd : Graph.IsPlanarOrthogonalDrawing G d)
    {i j : Nat} (hi : i < G.2.length) (hj : j < G.2.length)
    {e f : Point × Point} (he : e ∈ (route G d i).consecutivePairs)
    (hf : f ∈ (route G d j).consecutivePairs)
    (hef : e = f ∨ e = (f.2, f.1)) : i = j := by
  by_contra hij
  have ha := axisAligned_of_length_eq_one (route_unit hd hi he)
  obtain ⟨p, hp, _, hng⟩ := nonGrid_contact_of_direction_eq ha ha rfl
  have hp' : p ∈ segment f.1 f.2 := by
    rcases hef with rfl | rfl
    · exact hp
    · simpa only [Cslib.Orthogonal.segment, _root_.segment_symm] using hp
  have hpi : p ∈ support (d.2.getD i []) := by
    rw [← support_route hd hi]
    exact Or.inr ⟨e, he, hp⟩
  have hpj : p ∈ support (d.2.getD j []) := by
    rw [← support_route hd hj]
    exact Or.inr ⟨f, hf, hp'⟩
  obtain ⟨v, _, _, _, hv⟩ := hd.contacts i hi j hj hij p hpi hpj
  exact hng (Graph.drawingPosition G d v) hv

/-- At a common source vertex, distinct routes have distinct compass exits.
This applies at either end of a route: the segments may be oriented outward
independently of the order in the route's stored point list. -/
theorem directions_ne (hd : Graph.IsPlanarOrthogonalDrawing G d)
    {i j : Nat} (hi : i < G.2.length) (hj : j < G.2.length) (hij : i ≠ j)
    {a b c : Point} (hab : AxisAligned a b) (hac : AxisAligned a c)
    (hb : segment a b ⊆ support (route G d i))
    (hc : segment a c ⊆ support (route G d j)) :
    direction a b ≠ direction a c := by
  apply direction_ne_of_grid_contacts hab hac
  intro p hp hq
  have hpi := hb hp
  have hpj := hc hq
  rw [support_route hd hi] at hpi
  rw [support_route hd hj] at hpj
  obtain ⟨v, _, _, _, hv⟩ := hd.contacts i hi j hj hij p hpi hpj
  exact ⟨Graph.drawingPosition G d v, hv⟩

#print axioms route_bounds
#print axioms interior_not_vertex
#print axioms interior_route_unique
#print axioms interior_position_unique
#print axioms segment_route_unique
#print axioms directions_ne
end SourceCountingReduction.DrawingUnitRoutes
