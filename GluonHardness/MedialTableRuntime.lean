import GluonHardness.ChainTableRuntime
import GluonHardness.EncodedMedialTable
namespace SourceCountingReduction.MedialTableRuntime
open Turing.MultiTapeTM EncodedMedialTable
open ColoredWordRuntime GadgetTableRuntime
abbrev rotationEncoding := encList encUnary
abbrev inputEncoding := encPair encUnary (encPair encUnary rotationEncoding)
@[fun_prop] theorem wireRecord_polytime : ComputableInPolyTime
    (fun x : List Nat × Nat => wireRecord x.1 x.2)
    (encPair rotationEncoding encUnary) wireEncoding := by
  unfold wireRecord
  simp only [←List.getD_eq_getElem?_getD]
  fun_prop
@[fun_prop] theorem wires_polytime : ComputableInPolyTime
    (fun x : Nat × List Nat => wires x.1 x.2)
    (encPair encUnary rotationEncoding) wiresEncoding := by
  unfold wires
  apply ComputableInPolyTime.of_tidy
  apply ComputableTidilyInPolyTime.mapWithInput (encA := encUnary)
  · exact (show ComputableInPolyTime (fun x : Nat × List Nat => List.range (x.1*2))
      (encPair encUnary rotationEncoding) (encList encUnary) by fun_prop).tidy
  · exact (wireRecord_polytime.comp (show ComputableInPolyTime
      (fun x : (Nat × List Nat) × Nat => (x.1.2,x.2))
      (encPair (encPair encUnary rotationEncoding) encUnary)
      (encPair rotationEncoding encUnary) by fun_prop)).tidy
@[fun_prop] theorem compile_polytime : ComputableInPolyTime
    (fun x : Nat × Nat × List Nat => compile x.1 x.2.1 x.2.2)
    inputEncoding wordEncoding := by
  have hprep : ComputableInPolyTime
      (fun x : Nat × Nat × List Nat => (x.1,(x.2.1,wires x.1 x.2.2)))
      inputEncoding ChainTableRuntime.inputEncoding := by fun_prop
  have h := ChainTableRuntime.compile_polytime.comp hprep
  exact h
#print axioms wireRecord_polytime
#print axioms wires_polytime
#print axioms compile_polytime
end SourceCountingReduction.MedialTableRuntime
