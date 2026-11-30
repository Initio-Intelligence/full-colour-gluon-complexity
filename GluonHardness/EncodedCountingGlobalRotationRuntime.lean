import GluonHardness.EncodedCountingGlobalRotation
import GluonHardness.EncodedCountingGlobalGraphRuntime

namespace EncodedCountingGlobalRotation
open Turing.MultiTapeTM SourceCountingReduction
set_option maxHeartbeats 3000000
attribute [local irreducible] chainTable wheelTable

@[fun_prop] theorem swap_polytime : ComputableInPolyTime
    (fun p : Nat×Nat×Nat=>EncodedCountingColorMixerStripArithmetic.swapNumber p.1 p.2.1 p.2.2)
    (encPair encUnary (encPair encUnary encUnary)) encUnary := by
  unfold EncodedCountingColorMixerStripArithmetic.swapNumber
  fun_prop

@[fun_prop] theorem stripSize_polytime : ComputableInPolyTime stripSize encUnary encUnary := by unfold stripSize; fun_prop
@[fun_prop] theorem leftSize_polytime : ComputableInPolyTime leftSize encUnary encUnary := by unfold leftSize; fun_prop
@[fun_prop] theorem longSize_polytime : ComputableInPolyTime longSize encUnary encUnary := by unfold longSize; fun_prop

@[fun_prop] theorem stripTable_polytime : ComputableInPolyTime EncodedCountingColorMixerStrip.rotation
    encUnary (encList encUnary) := by
  unfold EncodedCountingColorMixerStrip.rotation
  apply ComputableInPolyTime.mapWithInput (encA:=encUnary)
  · fun_prop
  · exact EncodedCountingColorMixerStrip.next_unary_polytime

attribute [local irreducible] EncodedCountingColorMixerStrip.rotation

@[fun_prop] theorem stripPrev_polytime : ComputableInPolyTime (fun p : Nat×Nat=>stripPrev p.1 p.2)
    (encPair encUnary encUnary) encUnary := by unfold stripPrev; fun_prop
attribute [local irreducible] stripPrev

@[fun_prop] theorem leftNext_polytime : ComputableInPolyTime (fun p : Nat×Nat=>leftNext p.1 p.2)
    (encPair encUnary encUnary) encUnary := by unfold leftNext; fun_prop
attribute [local irreducible] leftNext

@[fun_prop] theorem longNext_polytime : ComputableInPolyTime (fun p : Nat×Nat=>longNext p.1 p.2)
    (encPair encUnary encUnary) encUnary := by unfold longNext; fun_prop
attribute [local irreducible] longNext

@[fun_prop] theorem longTable_polytime : ComputableInPolyTime longTable encUnary (encList encUnary) := by
  unfold longTable
  apply ComputableInPolyTime.mapWithInput (encA:=encUnary)
  · fun_prop
  · exact longNext_polytime
attribute [local irreducible] longTable

@[fun_prop] theorem longPrev_polytime : ComputableInPolyTime (fun p : Nat×Nat=>longPrev p.1 p.2)
    (encPair encUnary encUnary) encUnary := by unfold longPrev; fun_prop
attribute [local irreducible] longPrev

@[fun_prop] theorem globalize_polytime : ComputableInPolyTime
    (fun p : Input×(Nat×Nat)=>globalize p.1 p.2.1 p.2.2)
    (encPair inputEncoding (encPair encUnary encUnary)) encUnary := by
  unfold globalize
  fun_prop
attribute [local irreducible] globalize

@[fun_prop] theorem baseNext_polytime : ComputableInPolyTime (fun p : Input×Nat=>baseNext p.1 p.2)
    (encPair inputEncoding encUnary) encUnary := by unfold baseNext; fun_prop
attribute [local irreducible] baseNext

@[fun_prop] theorem front_polytime : ComputableInPolyTime (fun p : Input×Nat=>front p.1 p.2)
    (encPair inputEncoding encUnary) encUnary := by unfold front; fun_prop
attribute [local irreducible] front

@[fun_prop] theorem back_polytime : ComputableInPolyTime (fun p : Input×Nat=>back p.1 p.2)
    (encPair inputEncoding encUnary) encUnary := by unfold back; fun_prop
attribute [local irreducible] back

@[fun_prop] theorem cutCode_polytime : ComputableInPolyTime (fun p : Input×Nat=>cutCode p.1 p.2)
    (encPair inputEncoding encUnary) encUnary := by unfold cutCode; fun_prop
attribute [local irreducible] cutCode

@[fun_prop] theorem cutCodes_polytime : ComputableInPolyTime cutCodes inputEncoding (encList encUnary) := by
  unfold cutCodes
  apply ComputableInPolyTime.mapWithInput (encA:=encUnary)
  · fun_prop
  · exact cutCode_polytime
attribute [local irreducible] cutCodes

@[fun_prop] theorem coarseInverse_polytime : ComputableInPolyTime (fun p : Input×Nat=>coarseInverse p.1 p.2)
    (encPair inputEncoding encUnary) encUnary := by
  have hfind : ComputableInPolyTime (fun p : List (Nat×Nat) × (Nat×Nat)=>p.1.idxOf p.2)
      (encPair (encList EncodedCoalitionRuntime.pairEncoding) EncodedCoalitionRuntime.pairEncoding) encUnary := by fun_prop
  have hget : ComputableInPolyTime (fun p : List (Nat×Nat) × Nat=>p.1.getD p.2 (0,0))
      (encPair (encList EncodedCoalitionRuntime.pairEncoding) encUnary) EncodedCoalitionRuntime.pairEncoding := by fun_prop
  unfold coarseInverse
  fun_prop
attribute [local irreducible] coarseInverse

@[fun_prop] theorem spliceInverse_polytime : ComputableInPolyTime (fun p : Input×Nat=>spliceInverse p.1 p.2)
    (encPair inputEncoding encUnary) encUnary := by
  have hc : ComputableInPolyTime (fun p : Input×Nat=>cutCodes p.1)
      (encPair inputEncoding encUnary) (encList encUnary) :=
    cutCodes_polytime.comp (ComputableInPolyTime.fst _ _)
  have hi : ComputableInPolyTime (fun p : Input×Nat=>(cutCodes p.1).idxOf p.2)
      (encPair inputEncoding encUnary) encUnary :=
    (ComputableInPolyTime.of_tidy (ComputableTidilyInPolyTime.idxOf encUnary)).comp
      (hc.prod (ComputableInPolyTime.snd _ _))
  have ha : ComputableInPolyTime (fun p : Input×Nat=>(p.1,(cutCodes p.1).idxOf p.2))
      (encPair inputEncoding encUnary) (encPair inputEncoding encUnary) :=
    (ComputableInPolyTime.fst _ _).prod hi
  have hj := coarseInverse_polytime.comp ha
  have hf : ComputableInPolyTime (fun p : List Nat×Nat×Nat×Nat=>
      if p.2.1<p.1.length then p.1.getD p.2.2.1 0 else p.2.2.2)
      (encPair (encList encUnary) (encPair encUnary (encPair encUnary encUnary))) encUnary := by fun_prop
  have hin : ComputableInPolyTime (fun p : Input×Nat=>
      (cutCodes p.1,((cutCodes p.1).idxOf p.2,
        (coarseInverse p.1 ((cutCodes p.1).idxOf p.2),p.2))))
      (encPair inputEncoding encUnary)
      (encPair (encList encUnary) (encPair encUnary (encPair encUnary encUnary))) :=
    hc.prod (hi.prod (hj.prod (ComputableInPolyTime.snd _ _)))
  have hh := hf.comp hin
  simpa only [Function.comp_def,spliceInverse] using hh
attribute [local irreducible] spliceInverse

@[fun_prop] theorem compile_polytime : ComputableInPolyTime compile inputEncoding (encList encUnary) := by
  have hn : ComputableInPolyTime (fun x : Input=>2*EncodedCountingGlobalGraph.edgeCount x)
      inputEncoding encUnary := ComputableInPolyTime.unary_mul.comp
        ((ComputableInPolyTime.const 2).prod EncodedCountingGlobalGraph.edgeCount_polytime)
  have hl : ComputableInPolyTime (fun x : Input=>List.range (2*EncodedCountingGlobalGraph.edgeCount x))
      inputEncoding (encList encUnary) :=
    (ComputableInPolyTime.of_tidy ComputableTidilyInPolyTime.range).comp hn
  have ha : ComputableInPolyTime (fun p : Input×Nat=>(p.1,spliceInverse p.1 p.2))
      (encPair inputEncoding encUnary) (encPair inputEncoding encUnary) :=
    (ComputableInPolyTime.fst _ _).prod spliceInverse_polytime
  have hb := baseNext_polytime.comp ha
  unfold compile
  apply ComputableInPolyTime.mapWithInput (encA:=encUnary)
  · exact hl
  · exact hb

end EncodedCountingGlobalRotation
