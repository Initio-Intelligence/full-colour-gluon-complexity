import GluonHardness.DrawingSATIncidence
import Complexity.Computability.Geometry.Orthogonal.Subdivision
import Complexity.Computability.Complexity.Problems.SAT.ExactOne.DrawingPolyTime

/-! Executable bounded unit routes for the actual emitted SAT-source drawing.
The budget is the proved wire-length polynomial, supplied in unary. All source
formula/drawing metadata is retained by `withRoutes`; no drawing premise is taken. -/
set_option maxRecDepth 10000
namespace SourceCountingReduction.EncodedSourceRoutes
open Cslib.Logic.PL Cslib.Complexity Cslib.Orthogonal SAT.ExactOne Turing.MultiTapeTM

def size (φ : CNF Nat) : Nat := (toSharpThreeSAT φ).length+(toSharpThreeSAT φ).vars.length+1

def budget (φ : CNF Nat) : Nat := 31029887000000 * size φ ^ 2

def gridBound (φ : CNF Nat) : Nat := DrawingSATIncidence.compiledBound φ+1

def graph (φ : CNF Nat) : Graph := SAT.incidenceGraph (SourceCountingReduction.compile φ).1

def drawing (φ : CNF Nat) : Graph.OrthogonalDrawing := (SourceCountingReduction.compile φ).2

def boundedRoutes (budget : Nat) (G : Graph) (d : Graph.OrthogonalDrawing) : List Route :=
  (List.range G.2.length).map (fun i=>subdivideWithin budget (sourceRoute G d i))

def routes (φ : CNF Nat) : List Route := boundedRoutes (budget φ) (graph φ) (drawing φ)

/-- The actual source formula and drawing, plus unary grid bound and unit routes. -/
def withRoutes (φ : CNF Nat) : (CNF Nat × Graph.OrthogonalDrawing) × (Nat × List Route) :=
  (SourceCountingReduction.compile φ,(gridBound φ,routes φ))

theorem wire_bound (φ : CNF Nat) : Graph.drawingWireLength (drawing φ)≤budget φ :=
  (toDrawnPlanarPositiveOneInExactThreeSATThree_costs (toSharpThreeSAT φ)).2.2.2.2.2

theorem route_wire_bound (φ : CNF Nat) (i : Nat) (hi : i<(graph φ).2.length) :
    wireLength (sourceRoute (graph φ) (drawing φ) i)≤budget φ := by
  have hi' : i<(drawing φ).2.length := by
    rw [show (drawing φ).2.length=(graph φ).2.length from (drawing_compile φ).edgeCount]
    exact hi
  rw [wireLength_sourceRoute]
  have hm : (drawing φ).2.getD i []∈(drawing φ).2 := by
    rw [List.getD_eq_getElem _ _ hi']
    exact List.getElem_mem hi'
  exact (List.le_sum_of_mem (List.mem_map.mpr ⟨_,hm,rfl⟩)).trans (wire_bound φ)

theorem subdivide_eq (φ : CNF Nat) (i : Nat) (hi : i<(graph φ).2.length) :
    subdivideWithin (budget φ) (sourceRoute (graph φ) (drawing φ) i)=
      DrawingUnitRoutes.route (graph φ) (drawing φ) i :=
  subdivideWithin_eq_of_wireLength_le (sourceRoute_regular (drawing_compile φ) hi).1
    (route_wire_bound φ i hi)

theorem routes_length (φ : CNF Nat) : (routes φ).length=(graph φ).2.length := by
  simp [routes,boundedRoutes]

theorem routes_lookup (φ : CNF Nat) (i : Nat) (hi : i<(graph φ).2.length) :
    (routes φ).getD i []=DrawingUnitRoutes.route (graph φ) (drawing φ) i := by
  rw [List.getD_eq_getElem _ _ (by simpa only [routes_length] using hi)]
  simp only [routes,boundedRoutes,List.getElem_map,List.getElem_range]
  exact subdivide_eq φ i hi

theorem grid_fits (φ : CNF Nat) : Graph.drawingFits (drawing φ) (gridBound φ) (gridBound φ) :=
  DrawingSATIncidence.compiled_fits φ

theorem withRoutes_source (φ : CNF Nat) : (withRoutes φ).1=SourceCountingReduction.compile φ := rfl

@[fun_prop] theorem size_polytime : ComputableInPolyTime size encCNF encUnary := by
  have hl := CNF.computableInPolyTime_length (encV:=encNat) computableInPolyTime_toSharpThreeSAT
  have hv := CNF.computableInPolyTime_vars_length (encV:=encNat) computableInPolyTime_toSharpThreeSAT
  unfold size
  fun_prop

@[fun_prop] theorem budget_polytime : ComputableInPolyTime budget encCNF encUnary := by
  unfold budget
  simp only [pow_two]
  fun_prop

@[fun_prop] theorem gridBound_polytime : ComputableInPolyTime gridBound encCNF encUnary := by
  change ComputableInPolyTime (fun φ=>14516280000*size φ+1) encCNF encUnary
  fun_prop

@[fun_prop] theorem graph_polytime : ComputableInPolyTime graph encCNF encGraph :=
  (SAT.computableInPolyTime_incidenceGraph encNat).comp
    (computableInPolyTime_compile.fst')

@[fun_prop] theorem drawing_polytime : ComputableInPolyTime drawing encCNF Graph.encOrthogonalDrawing :=
  computableInPolyTime_compile.snd'

abbrev boundedEncoding := encPair encUnary (encPair encGraph Graph.encOrthogonalDrawing)

@[fun_prop] theorem boundedRoutes_polytime : ComputableInPolyTime
    (fun p : Nat × (Graph × Graph.OrthogonalDrawing)=>boundedRoutes p.1 p.2.1 p.2.2)
    boundedEncoding (encList encRoute) := by
  unfold boundedRoutes
  apply ComputableInPolyTime.mapWithInput (encA:=encUnary)
  · fun_prop
  · have hr : ComputableInPolyTime
        (fun p : (Nat × (Graph × Graph.OrthogonalDrawing)) × Nat=>sourceRoute p.1.2.1 p.1.2.2 p.2)
        (encPair boundedEncoding encUnary) encRoute :=
      DrawingNative.sourceRoute.comp (show ComputableInPolyTime
        (fun p : (Nat × (Graph × Graph.OrthogonalDrawing)) × Nat=>(p.1.2,p.2))
        (encPair boundedEncoding encUnary) DrawingNative.encSourceIndex by fun_prop)
    exact computableInPolyTime_subdivideWithin.comp
      ((show ComputableInPolyTime (fun p : (Nat × (Graph × Graph.OrthogonalDrawing)) × Nat=>p.1.1)
        (encPair boundedEncoding encUnary) encUnary by fun_prop).prod hr)

attribute [local irreducible] boundedRoutes budget graph drawing SourceCountingReduction.compile

set_option maxHeartbeats 1000000 in
@[fun_prop] theorem routes_polytime : ComputableInPolyTime routes encCNF (encList encRoute) := by
  unfold routes
  exact boundedRoutes_polytime.comp (budget_polytime.prod (graph_polytime.prod drawing_polytime))

@[fun_prop] theorem withRoutes_polytime : ComputableInPolyTime withRoutes encCNF
    (encPair (encPair encCNF Graph.encOrthogonalDrawing) (encPair encUnary (encList encRoute))) := by
  unfold withRoutes
  fun_prop

#print axioms routes_lookup
#print axioms budget_polytime
#print axioms gridBound_polytime
#print axioms routes_polytime
#print axioms withRoutes_polytime
end SourceCountingReduction.EncodedSourceRoutes
