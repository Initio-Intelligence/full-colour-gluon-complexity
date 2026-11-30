import GluonHardness.EncodedCountingGlobalGraph

namespace EncodedCountingGlobalGraph
open Turing.MultiTapeTM SourceCountingReduction
set_option maxHeartbeats 200000

@[fun_prop] theorem stripEdges_polytime : ComputableInPolyTime stripEdges encUnary encUnary := by
  unfold stripEdges
  fun_prop

@[fun_prop] theorem vertices_polytime : ComputableInPolyTime vertices inputEncoding encUnary := by
  unfold vertices
  fun_prop

@[fun_prop] theorem edgeCount_polytime : ComputableInPolyTime edgeCount inputEncoding encUnary := by
  unfold edgeCount
  fun_prop

@[fun_prop] theorem stripVertex_polytime : ComputableInPolyTime
    (fun p : Input × (Nat × Nat)=>stripVertex p.1 p.2.1 p.2.2)
    (encPair inputEncoding (encPair encUnary encUnary)) encUnary := by
  unfold stripVertex EncodedCoalition.corner
  fun_prop

attribute [local irreducible] stripVertex stripEdges wheelTable EncodedCoalition.chain
  EncodedCountingColorMixerStrip.edge wheelEntry chainEntry stripEntry

@[fun_prop] theorem wheelEntry_polytime : ComputableInPolyTime (fun p : Nat×Nat=>wheelEntry p.1 p.2)
    (encPair encUnary encUnary) EncodedCoalitionRuntime.edgeEncoding := by
  unfold wheelEntry
  have ht : ComputableInPolyTime (fun p : Nat×Nat=>wheelTable.getD p.2 ((0,0),0))
      (encPair encUnary encUnary) EncodedCoalitionRuntime.edgeEncoding :=
    (show ComputableInPolyTime (fun _ : Nat×Nat=>wheelTable) (encPair encUnary encUnary)
      EncodedCoalitionRuntime.edgeListEncoding from .const _).listGetDWithInput (by fun_prop) _
  have ha : ComputableInPolyTime (fun p : Nat×EncodedCoalition.Edge=>
      ((p.1*7+p.2.1.1,p.1*7+p.2.1.2),p.2.2))
      (encPair encUnary EncodedCoalitionRuntime.edgeEncoding) EncodedCoalitionRuntime.edgeEncoding := by
    fun_prop
  have hin : ComputableInPolyTime (fun p : Nat×Nat=>(p.1,wheelTable.getD p.2 ((0,0),0)))
      (encPair encUnary encUnary) (encPair encUnary EncodedCoalitionRuntime.edgeEncoding) :=
    (show ComputableInPolyTime (fun p : Nat×Nat=>p.1)
      (encPair encUnary encUnary) encUnary by fun_prop).pair ht
  have hh := ha.comp hin
  simpa only [Function.comp_def] using hh

@[fun_prop] theorem chainEntry_polytime : ComputableInPolyTime (fun p : Nat×Nat×Nat=>chainEntry p.1 p.2.1 p.2.2)
    (encPair encUnary (encPair encUnary encUnary)) EncodedCoalitionRuntime.edgeEncoding := by
  unfold chainEntry
  have ht : ComputableInPolyTime (fun p : Nat×Nat×Nat=>EncodedCoalition.chain.getD p.2.2 ((0,0),0))
      (encPair encUnary (encPair encUnary encUnary)) EncodedCoalitionRuntime.edgeEncoding :=
    (show ComputableInPolyTime (fun _ : Nat×Nat×Nat=>EncodedCoalition.chain)
      (encPair encUnary (encPair encUnary encUnary)) EncodedCoalitionRuntime.edgeListEncoding
      from .const _).listGetDWithInput (by fun_prop) _
  have ha : ComputableInPolyTime (fun p : (Nat×Nat)×EncodedCoalition.Edge=>
      ((p.1.1*7+p.1.2*14+p.2.1.1,p.1.1*7+p.1.2*14+p.2.1.2),p.2.2))
      (encPair (encPair encUnary encUnary) EncodedCoalitionRuntime.edgeEncoding)
      EncodedCoalitionRuntime.edgeEncoding := by fun_prop
  have hin : ComputableInPolyTime (fun p : Nat×Nat×Nat=>
      ((p.1,p.2.1),EncodedCoalition.chain.getD p.2.2 ((0,0),0)))
      (encPair encUnary (encPair encUnary encUnary))
      (encPair (encPair encUnary encUnary) EncodedCoalitionRuntime.edgeEncoding) :=
    (show ComputableInPolyTime (fun p : Nat×Nat×Nat=>(p.1,p.2.1))
      (encPair encUnary (encPair encUnary encUnary)) (encPair encUnary encUnary) by fun_prop).pair ht
  have hh := ha.comp hin
  simpa only [Function.comp_def] using hh

@[fun_prop] theorem stripEntry_polytime : ComputableInPolyTime
    (fun p : Input×(Nat×Nat)=>stripEntry p.1 p.2.1 p.2.2)
    (encPair inputEncoding (encPair encUnary encUnary)) EncodedCoalitionRuntime.edgeEncoding := by
  unfold stripEntry
  have hl : ComputableInPolyTime (fun p : Input×(Nat×Nat)=>
      (p.1,(p.2.1,(EncodedCountingColorMixerStrip.edge p.2.2).1)))
      (encPair inputEncoding (encPair encUnary encUnary))
      (encPair inputEncoding (encPair encUnary encUnary)) := by fun_prop
  have hr : ComputableInPolyTime (fun p : Input×(Nat×Nat)=>
      (p.1,(p.2.1,(EncodedCountingColorMixerStrip.edge p.2.2).2)))
      (encPair inputEncoding (encPair encUnary encUnary))
      (encPair inputEncoding (encPair encUnary encUnary)) := by fun_prop
  have hc : ComputableInPolyTime (fun p : Input×(Nat×Nat)=>
      EncodedCountingColorMixerStrip.classTable.getD (p.2.2%16) 0)
      (encPair inputEncoding (encPair encUnary encUnary)) encUnary :=
    (show ComputableInPolyTime (fun _ : Input×(Nat×Nat)=>EncodedCountingColorMixerStrip.classTable)
      (encPair inputEncoding (encPair encUnary encUnary)) (encList encUnary) from .const _).listGetDWithInput (by fun_prop) 0
  have he : ComputableInPolyTime (fun p : Input×(Nat×Nat)=>
      (stripVertex p.1 p.2.1 (EncodedCountingColorMixerStrip.edge p.2.2).1,
       stripVertex p.1 p.2.1 (EncodedCountingColorMixerStrip.edge p.2.2).2))
      (encPair inputEncoding (encPair encUnary encUnary)) (encPair encUnary encUnary) :=
    (stripVertex_polytime.comp hl).pair (stripVertex_polytime.comp hr)
  exact he.pair hc


@[fun_prop] theorem entry_polytime : ComputableInPolyTime (fun p : Input × Nat=>entry p.1 p.2)
    (encPair inputEncoding encUnary) EncodedCoalitionRuntime.edgeEncoding := by
  unfold entry
  fun_prop

attribute [local irreducible] entry

@[fun_prop] theorem data_polytime : ComputableInPolyTime data inputEncoding EncodedCoalitionRuntime.edgeListEncoding := by
  unfold data
  apply ComputableInPolyTime.mapWithInput
  · fun_prop
  · exact entry_polytime

@[fun_prop] theorem compile_polytime : ComputableInPolyTime compile inputEncoding outputEncoding := by
  unfold compile
  fun_prop

end EncodedCountingGlobalGraph
