import Complexity.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import GluonHardness.ColoredWordRuntime
import GluonHardness.EncodedGadgetTable
namespace SourceCountingReduction.GadgetTableRuntime
open Turing.MultiTapeTM EncodedGadgetTable ColoredWordRuntime
abbrev wireEncoding := encPair endpointEncoding endpointEncoding
abbrev wiresEncoding := encList wireEncoding
abbrev inputEncoding := encPair encUnary wiresEncoding

@[fun_prop] theorem div_pt {α : Type} {enc : α ↪ List Bool} {a b : α → Nat}
    (ha : ComputableInPolyTime a enc encUnary) (hb : ComputableInPolyTime b enc encUnary) :
    ComputableInPolyTime (fun x => a x / b x) enc encUnary :=
  ComputableInPolyTime.unary_div.comp (ha.prod hb)
@[fun_prop] theorem mod_pt {α : Type} {enc : α ↪ List Bool} {a b : α → Nat}
    (ha : ComputableInPolyTime a enc encUnary) (hb : ComputableInPolyTime b enc encUnary) :
    ComputableInPolyTime (fun x => a x % b x) enc encUnary :=
  ComputableInPolyTime.unary_mod.comp (ha.prod hb)
@[fun_prop] theorem lt_pt {α : Type} {enc : α ↪ List Bool} {a b : α → Nat}
    (ha : ComputableInPolyTime a enc encUnary) (hb : ComputableInPolyTime b enc encUnary) :
    ComputableInPolyTime (fun x => decide (a x < b x)) enc encBool :=
  ComputableInPolyTime.unary_lt' ha hb

@[fun_prop] theorem internalLabel_polytime : ComputableInPolyTime internalLabel encUnary encUnary := by
  unfold internalLabel
  simp only [←List.getD_eq_getElem?_getD]
  fun_prop
@[fun_prop] theorem internalLeft_polytime : ComputableInPolyTime internalLeft encUnary encUnary := by
  unfold internalLeft
  simp only [←List.getD_eq_getElem?_getD]
  fun_prop
@[fun_prop] theorem internalRight_polytime : ComputableInPolyTime internalRight encUnary encUnary := by
  unfold internalRight
  simp only [←List.getD_eq_getElem?_getD]
  fun_prop
@[fun_prop] theorem boundaryVertex_polytime : ComputableInPolyTime boundaryVertex encUnary encUnary := by
  unfold boundaryVertex
  simp only [←List.getD_eq_getElem?_getD]
  fun_prop
@[fun_prop] theorem boundaryEnd_polytime : ComputableInPolyTime boundaryEnd endpointEncoding encUnary := by
  unfold boundaryEnd
  fun_prop
@[fun_prop] theorem expandRecord_polytime : ComputableInPolyTime
    (fun x : (Nat × List Wire) × Nat => expandRecord x.1.1 x.1.2 x.2)
    (encPair inputEncoding encUnary) edgeEncoding := by
  unfold expandRecord
  simp only [←List.getD_eq_getElem?_getD]
  fun_prop
@[fun_prop] theorem expand_polytime : ComputableInPolyTime
    (fun x : Nat × List Wire => expand x.1 x.2) inputEncoding tableEncoding := by
  unfold expand
  apply ComputableInPolyTime.of_tidy
  apply ComputableTidilyInPolyTime.mapWithInput (encA := encUnary)
  · exact (show ComputableInPolyTime (fun x : Nat × List Wire => List.range (x.1*7+x.2.length))
      inputEncoding (encList encUnary) by fun_prop).tidy
  · exact expandRecord_polytime.tidy
@[fun_prop] theorem compile_polytime : ComputableInPolyTime
    (fun x : Nat × List Wire => compile x.1 x.2) inputEncoding wordEncoding :=
  ColoredWordRuntime.compile_polytime.comp expand_polytime
#print axioms expandRecord_polytime
#print axioms expand_polytime
#print axioms compile_polytime
end SourceCountingReduction.GadgetTableRuntime
