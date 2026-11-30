import GluonHardness.GadgetTableRuntime
import GluonHardness.EncodedChainTable
namespace SourceCountingReduction.ChainTableRuntime
open Turing.MultiTapeTM EncodedChainTable EncodedGadgetTable
open ColoredWordRuntime GadgetTableRuntime
abbrev inputEncoding := encPair encUnary (encPair encUnary wiresEncoding)
set_option maxHeartbeats 1000000
@[fun_prop] theorem boundaryPort_polytime : ComputableInPolyTime
    (fun x : Nat × Port => boundaryPort x.1 x.2)
    (encPair encUnary endpointEncoding) endpointEncoding := by
  unfold boundaryPort
  fun_prop
@[fun_prop] theorem chainRecord_polytime : ComputableInPolyTime
    (fun x : (Nat × Nat × List Wire) × Nat => chainRecord x.1.1 x.1.2.1 x.1.2.2 x.2)
    (encPair inputEncoding encUnary) wireEncoding := by
  unfold chainRecord
  simp only [←List.getD_eq_getElem?_getD]
  fun_prop
@[fun_prop] theorem chain_polytime : ComputableInPolyTime
    (fun x : Nat × Nat × List Wire => chain x.1 x.2.1 x.2.2)
    inputEncoding wiresEncoding := by
  unfold chain
  apply ComputableInPolyTime.of_tidy
  apply ComputableTidilyInPolyTime.mapWithInput (encA := encUnary)
  · exact (show ComputableInPolyTime
      (fun x : Nat × Nat × List Wire => List.range (x.1*(x.2.1*2)+x.2.2.length))
      inputEncoding (encList encUnary) by fun_prop).tidy
  · exact chainRecord_polytime.tidy
@[fun_prop] theorem compile_polytime : ComputableInPolyTime
    (fun x : Nat × Nat × List Wire => EncodedChainTable.compile x.1 x.2.1 x.2.2)
    inputEncoding wordEncoding := by
  have hsize : ComputableInPolyTime (fun x : Nat × Nat × List Wire => x.1*(x.2.1+1))
      inputEncoding encUnary :=
    ComputableInPolyTime.unary_mul'
      (ComputableInPolyTime.fst _ _)
      (ComputableInPolyTime.unary_add'
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))
        (ComputableInPolyTime.const 1))
  have h := GadgetTableRuntime.compile_polytime.comp (hsize.prod chain_polytime)
  exact h
#print axioms boundaryPort_polytime
#print axioms chainRecord_polytime
#print axioms chain_polytime
#print axioms compile_polytime
end SourceCountingReduction.ChainTableRuntime
