import GluonHardness.DrawingSubdivisionVertices

/-! The actual route-position edge indexing is injective even after forgetting
edge orientation. Thus selecting the used grid edges does not collapse parallel
source edges or distinct segments of a single route. -/
namespace SourceCountingReduction.DrawingSubdivisionEdges
open Cslib.Complexity Cslib.Orthogonal DrawingUnitRoutes

abbrev Edge (G : Graph) (d : Graph.OrthogonalDrawing) :=
  Σ i : Fin G.2.length, Fin ((route G d i.val).length - 1)

def endpoints (G : Graph) (d : Graph.OrthogonalDrawing) (e : Edge G d) : Point × Point :=
  ((route G d e.1.val)[e.2.val]'(by have := e.2.isLt; omega),
    (route G d e.1.val)[e.2.val + 1]'(by have := e.2.isLt; omega))

theorem endpoints_mem (G : Graph) (d : Graph.OrthogonalDrawing) (e : Edge G d) :
    endpoints G d e ∈ (route G d e.1.val).consecutivePairs := by
  have hk : e.2.val < (route G d e.1.val).consecutivePairs.length := by
    simp only [List.consecutivePairs, List.length_zip, List.length_tail]
    have := e.2.isLt
    omega
  have hm := List.getElem_mem hk
  simpa only [List.consecutivePairs, List.getElem_zip, List.getElem_tail, endpoints] using hm

theorem endpoints_unit {G : Graph} {d : Graph.OrthogonalDrawing}
    (hd : Graph.IsPlanarOrthogonalDrawing G d) (e : Edge G d) :
    length (endpoints G d e).1 (endpoints G d e).2 = 1 :=
  route_unit hd e.1.isLt (endpoints_mem G d e)

/-- Equality as unoriented unit edges forces equality of both source-route
and route-position indices. This includes routes of length exactly one edge. -/
theorem endpoints_unique {G : Graph} {d : Graph.OrthogonalDrawing}
    (hd : Graph.IsPlanarOrthogonalDrawing G d) (e f : Edge G d)
    (he : endpoints G d e = endpoints G d f ∨
      endpoints G d e = ((endpoints G d f).2, (endpoints G d f).1)) : e = f := by
  have hij := segment_route_unique hd e.1.isLt f.1.isLt
    (endpoints_mem G d e) (endpoints_mem G d f) he
  rcases e with ⟨i, k⟩
  rcases f with ⟨j, l⟩
  have hij' : i = j := Fin.ext hij
  subst j
  have hn := route_nodup hd i.isLt
  rcases he with he | he
  · have hp := congrArg Prod.fst he
    change (route G d i.val)[k.val] = (route G d i.val)[l.val] at hp
    have hkl : k = l := Fin.ext (hn.getElem_inj_iff.mp hp)
    subst l
    rfl
  · have hp := congrArg Prod.fst he
    have hq := congrArg Prod.snd he
    change (route G d i.val)[k.val] = (route G d i.val)[l.val + 1] at hp
    change (route G d i.val)[k.val + 1] = (route G d i.val)[l.val] at hq
    have h0 := hn.getElem_inj_iff.mp hp
    have h1 := hn.getElem_inj_iff.mp hq
    omega

theorem endpoints_injective {G : Graph} {d : Graph.OrthogonalDrawing}
    (hd : Graph.IsPlanarOrthogonalDrawing G d) : Function.Injective (endpoints G d) :=
  fun e f he => endpoints_unique hd e f (Or.inl he)

#print axioms endpoints_mem
#print axioms endpoints_unit
#print axioms endpoints_unique
#print axioms endpoints_injective
end SourceCountingReduction.DrawingSubdivisionEdges
