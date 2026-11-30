import GluonHardness.EncodedGridRotation
import GluonHardness.EncodedRibbonReindex
import Complexity.Computability.Geometry.Orthogonal.Subdivision

/-! Source-endpoint coordinates and first-return tables from explicitly supplied
unit routes. Binary coordinates are clamped to the unary grid bounds, so the
program remains polynomial on every input, including malformed drawings. -/
set_option maxHeartbeats 600000
namespace SourceCountingReduction.EncodedDrawingEndpoints
open Cslib.Orthogonal Turing.MultiTapeTM

def point (w h : Nat) (p : Point) : Nat × Nat := (min w p.1.toNat,min h p.2.toNat)

def unit (w h : Nat) (a b : Nat × Nat) : Nat :=
  if a.1<b.1 then EncodedGridRotation.horizontal h a.1 a.2 0
  else if b.1<a.1 then EncodedGridRotation.horizontal h b.1 a.2 1
  else if a.2<b.2 then EncodedGridRotation.vertical w h a.1 a.2 0
  else EncodedGridRotation.vertical w h a.1 b.2 1

def segment (w h : Nat) (a b : Point) : Nat := unit w h (point w h a) (point w h b)

def ends (r : Route) (s : Nat) : Point × Point :=
  if s%2=0 then (r.getD 0 (0,0),r.getD 1 (0,0))
  else (r.getD (r.length-2) (0,0),r.getD (r.length-1) (0,0))

def routeEndpoint (w h : Nat) (r : Route) (s : Nat) : Nat :=
  let e := ends r s
  let k := segment w h e.1 e.2
  if s%2=0 then k else EncodedGridRotation.flip k

def endpoint (w h : Nat) (routes : List Route) (i : Nat) : Nat :=
  routeEndpoint w h (routes.getD (i/2) []) i

def coordinates (w h : Nat) (routes : List Route) : List Nat :=
  (List.range (routes.length*2)).map (endpoint w h routes)

def compile (w h : Nat) (routes : List Route) : List Nat :=
  EncodedRibbonReindex.compile (EncodedGridRotation.compile w h) (coordinates w h routes)

abbrev pairEncoding := encPair encUnary encUnary
abbrev inputEncoding := encPair pairEncoding (encList encRoute)

@[fun_prop] theorem point_polytime : ComputableInPolyTime
    (fun p : (Nat × Nat) × Point=>point p.1.1 p.1.2 p.2)
    (encPair pairEncoding encPoint) pairEncoding := by
  unfold point encPoint
  have hx : ComputableInPolyTime
      (fun p : (Nat × Nat) × Point=>min p.1.1 p.2.1.toNat)
      (encPair pairEncoding (encPair encIntBin encIntBin)) encUnary := by
    exact ComputableInPolyTime.binary_min_unary.comp
      ((show ComputableInPolyTime (fun p : (Nat × Nat) × Point=>p.1.1)
        (encPair pairEncoding (encPair encIntBin encIntBin)) encUnary by fun_prop).pair
        (ComputableInPolyTime.intBin_toNat.comp (by fun_prop)))
  have hy : ComputableInPolyTime
      (fun p : (Nat × Nat) × Point=>min p.1.2 p.2.2.toNat)
      (encPair pairEncoding (encPair encIntBin encIntBin)) encUnary := by
    exact ComputableInPolyTime.binary_min_unary.comp
      ((show ComputableInPolyTime (fun p : (Nat × Nat) × Point=>p.1.2)
        (encPair pairEncoding (encPair encIntBin encIntBin)) encUnary by fun_prop).pair
        (ComputableInPolyTime.intBin_toNat.comp (by fun_prop)))
  exact hx.pair hy

@[fun_prop] theorem unit_polytime : ComputableInPolyTime
    (fun p : (Nat × Nat) × ((Nat × Nat) × (Nat × Nat))=>unit p.1.1 p.1.2 p.2.1 p.2.2)
    (encPair pairEncoding (encPair pairEncoding pairEncoding)) encUnary := by
  unfold unit EncodedGridRotation.horizontal EncodedGridRotation.vertical
  fun_prop

@[fun_prop] theorem segment_polytime : ComputableInPolyTime
    (fun p : (Nat × Nat) × (Point × Point)=>segment p.1.1 p.1.2 p.2.1 p.2.2)
    (encPair pairEncoding (encPair encPoint encPoint)) encUnary := by
  have ha := point_polytime.comp (show ComputableInPolyTime
    (fun p : (Nat × Nat) × (Point × Point)=>(p.1,p.2.1))
    (encPair pairEncoding (encPair encPoint encPoint)) (encPair pairEncoding encPoint) by fun_prop)
  have hb := point_polytime.comp (show ComputableInPolyTime
    (fun p : (Nat × Nat) × (Point × Point)=>(p.1,p.2.2))
    (encPair pairEncoding (encPair encPoint encPoint)) (encPair pairEncoding encPoint) by fun_prop)
  have hab : ComputableInPolyTime
      (fun p : (Nat × Nat) × (Point × Point)=>(point p.1.1 p.1.2 p.2.1,point p.1.1 p.1.2 p.2.2))
      (encPair pairEncoding (encPair encPoint encPoint)) (encPair pairEncoding pairEncoding) := ha.pair hb
  exact unit_polytime.comp ((ComputableInPolyTime.fst pairEncoding (encPair encPoint encPoint)).pair hab)

attribute [local irreducible] point unit segment

@[fun_prop] theorem ends_polytime : ComputableInPolyTime
    (fun p : Route × Nat=>ends p.1 p.2) (encPair encRoute encUnary) (encPair encPoint encPoint) := by
  unfold ends
  fun_prop

@[fun_prop] theorem routeEndpoint_polytime : ComputableInPolyTime
    (fun p : (Nat × Nat) × (Route × Nat)=>routeEndpoint p.1.1 p.1.2 p.2.1 p.2.2)
    (encPair pairEncoding (encPair encRoute encUnary)) encUnary := by
  have he := ends_polytime.comp (ComputableInPolyTime.snd pairEncoding (encPair encRoute encUnary))
  have hs := segment_polytime.comp
    ((ComputableInPolyTime.fst pairEncoding (encPair encRoute encUnary)).pair he)
  have hc : ComputableInPolyTime (fun p : (Nat × Nat) × (Route × Nat)=>decide (p.2.2%2=0))
      (encPair pairEncoding (encPair encRoute encUnary)) encBool := by fun_prop
  simpa only [routeEndpoint,Function.comp_def,decide_eq_true_eq] using
    hc.ite' hs (EncodedGridRotation.flip_polytime.comp hs)

attribute [local irreducible] ends routeEndpoint

@[fun_prop] theorem endpoint_polytime : ComputableInPolyTime
    (fun p : ((Nat × Nat) × List Route) × Nat=>endpoint p.1.1.1 p.1.1.2 p.1.2 p.2)
    (encPair inputEncoding encUnary) encUnary := by
  have hr : ComputableInPolyTime
      (fun p : ((Nat × Nat) × List Route) × Nat=>(p.1.2.getD (p.2/2) [],p.2))
      (encPair inputEncoding encUnary) (encPair encRoute encUnary) := by fun_prop
  exact routeEndpoint_polytime.comp
    ((show ComputableInPolyTime (fun p : ((Nat × Nat) × List Route) × Nat=>p.1.1)
      (encPair inputEncoding encUnary) pairEncoding by fun_prop).pair hr)

@[fun_prop] theorem coordinates_polytime : ComputableInPolyTime
    (fun p : (Nat × Nat) × List Route=>coordinates p.1.1 p.1.2 p.2)
    inputEncoding (encList encUnary) := by
  unfold coordinates
  apply ComputableInPolyTime.mapWithInput (encA:=encUnary)
  · fun_prop
  · exact endpoint_polytime

@[fun_prop] theorem compile_polytime : ComputableInPolyTime
    (fun p : (Nat × Nat) × List Route=>compile p.1.1 p.1.2 p.2)
    inputEncoding (encList encUnary) := by
  unfold compile
  fun_prop

#print axioms compile_polytime
end SourceCountingReduction.EncodedDrawingEndpoints
