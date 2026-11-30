import GluonHardness.EncodedRegularizerRotationBounds
import GluonHardness.EncodedCubicIncidenceRuntime
import GluonHardness.ISRegularizerRuntime
import Complexity.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration

namespace SourceCountingReduction.EncodedRegularizerRotationRuntime
open Turing.MultiTapeTM Cslib.Complexity CNFIndependentRuntime EncodedRegularizerRotation
open EncodedISRegularizer (deficits gadgetEdges)
abbrev inputEncoding := EncodedCubicIncidenceRuntime.inputEncoding
abbrev stateEncoding := encPair encUnary (encList encUnary)
set_option maxHeartbeats 500000
attribute [local irreducible] EncodedISRegularizer.deficits EncodedISRegularizer.gadgetEdges
  EncodedCubicIncidence.representative attachNext attachTable graphPrefix

@[fun_prop] theorem attachNext_polytime : ComputableInPolyTime
    (fun x : ((Nat × Nat) × List Nat) × Nat => attachNext x.1.1.1 x.1.1.2 x.1.2 x.2)
    (encPair (encPair (encPair encUnary encUnary) (encList encUnary)) encUnary) encUnary := by
  unfold attachNext
  fun_prop

@[fun_prop] theorem attachTable_polytime : ComputableInPolyTime
    (fun x : (Nat × Nat) × List Nat => attachTable x.1.1 x.1.2 x.2)
    (encPair (encPair encUnary encUnary) (encList encUnary)) (encList encUnary) := by
  unfold attachTable
  apply ComputableInPolyTime.mapWithInput (encA:=encUnary)
  · fun_prop
  · exact attachNext_polytime

@[fun_prop] theorem graphPrefix_polytime : ComputableInPolyTime
    (fun x : (Nat × List EncodedCNFIndependent.Edge) × Nat => graphPrefix x.1.1 x.1.2 x.2)
    (encPair ISRegularizerRuntime.graphInputEncoding encUnary) graphEncoding := by
  unfold graphPrefix
  apply ComputableInPolyTime.listAppend'
  · fun_prop
  · apply ComputableInPolyTime.of_tidy
    apply ComputableTidilyInPolyTime.flatMapWithInput (encA:=encUnary)
    · exact (show ComputableInPolyTime
        (fun x : (Nat × List EncodedCNFIndependent.Edge) × Nat => List.range x.2)
        (encPair ISRegularizerRuntime.graphInputEncoding encUnary) (encList encUnary) by fun_prop).tidy
    · apply ComputableInPolyTime.tidy
      exact ISRegularizerRuntime.gadgetEdges_polytime.comp (show ComputableInPolyTime
        (fun x : ((Nat × List EncodedCNFIndependent.Edge) × Nat) × Nat =>
          ((x.1.1.1,(deficits x.1.1.1 x.1.1.2).getD x.2 0),x.2))
        (encPair (encPair ISRegularizerRuntime.graphInputEncoding encUnary) encUnary)
        (encPair (encPair encUnary encUnary) encUnary) by fun_prop)

@[fun_prop] theorem step_polytime : ComputableInPolyTime
    (fun x : Input × State => EncodedRegularizerRotation.step x.1 x.2) (encPair inputEncoding stateEncoding) stateEncoding := by
  have hp : ComputableInPolyTime
      (fun x : Input × State => graphPrefix x.1.1 x.1.2.1 x.2.1)
      (encPair inputEncoding stateEncoding) graphEncoding :=
    graphPrefix_polytime.comp (show ComputableInPolyTime
      (fun x : Input × State => ((x.1.1,x.1.2.1),x.2.1))
      (encPair inputEncoding stateEncoding) (encPair ISRegularizerRuntime.graphInputEncoding encUnary) by fun_prop)
  have hd : ComputableInPolyTime
      (fun x : Input × State => deficits x.1.1 x.1.2.1)
      (encPair inputEncoding stateEncoding) (encList encUnary) :=
    ISRegularizerRuntime.deficits_polytime.comp (show ComputableInPolyTime
      (fun x : Input × State => (x.1.1,x.1.2.1))
      (encPair inputEncoding stateEncoding) ISRegularizerRuntime.graphInputEncoding by fun_prop)
  have ha : ComputableInPolyTime
      (fun x : Input × State => EncodedCubicIncidence.representative
        (graphPrefix x.1.1 x.1.2.1 x.2.1) ((deficits x.1.1 x.1.2.1).getD x.2.1 0))
      (encPair inputEncoding stateEncoding) encUnary :=
    EncodedCubicIncidenceRuntime.representative_polytime.comp
      (hp.pair (show ComputableInPolyTime
        (fun x : Input × State => (deficits x.1.1 x.1.2.1).getD x.2.1 0)
        (encPair inputEncoding stateEncoding) encUnary by fun_prop))
  have hpair : ComputableInPolyTime
      (fun x : Input × State =>
        ((graphPrefix x.1.1 x.1.2.1 x.2.1).length,
          EncodedCubicIncidence.representative (graphPrefix x.1.1 x.1.2.1 x.2.1)
            ((deficits x.1.1 x.1.2.1).getD x.2.1 0)))
      (encPair inputEncoding stateEncoding) (encPair encUnary encUnary) :=
    (show ComputableInPolyTime
      (fun x : Input × State => (graphPrefix x.1.1 x.1.2.1 x.2.1).length)
      (encPair inputEncoding stateEncoding) encUnary by fun_prop).pair ha
  have hargs : ComputableInPolyTime
      (fun x : Input × State =>
        (((graphPrefix x.1.1 x.1.2.1 x.2.1).length,
          EncodedCubicIncidence.representative (graphPrefix x.1.1 x.1.2.1 x.2.1)
            ((deficits x.1.1 x.1.2.1).getD x.2.1 0)),x.2.2))
      (encPair inputEncoding stateEncoding)
      (encPair (encPair encUnary encUnary) (encList encUnary)) :=
    hpair.pair (show ComputableInPolyTime (fun x : Input × State=>x.2.2)
      (encPair inputEncoding stateEncoding) (encList encUnary) by fun_prop)
  have ht := attachTable_polytime.comp hargs
  exact (show ComputableInPolyTime (fun x : Input × State=>x.2.1+1)
    (encPair inputEncoding stateEncoding) encUnary by fun_prop).pair ht

def fuel (x : Input) : Nat := (deficits x.1 x.2.1).length

def entryBound (x : Input) : Nat := x.2.2.sum+(x.2.1.length+8*fuel x+8)*2

def lengthBound (x : Input) : Nat := x.2.2.length+(x.2.1.length+8*fuel x+8)*2

def runtimeBound (x : Input) : Nat := 2*fuel x+1+lengthBound x*(2*entryBound x+1)

theorem runtimeBound_polybounded : PolyBounded (fun x=> (inputEncoding x).length) runtimeBound := by
  have hf : PolyBounded (fun x=> (inputEncoding x).length) fuel := by
    have hh : ComputableInPolyTime fuel inputEncoding encUnary := by unfold fuel; fun_prop
    simpa only [encUnary_apply,List.length_replicate] using hh.tidy.polyBounded_length
  have he : PolyBounded (fun x=> (inputEncoding x).length) (fun x : Input=>x.2.1.length) := by
    have hh : ComputableInPolyTime (fun x : Input=>x.2.1.length) inputEncoding encUnary := by fun_prop
    simpa only [encUnary_apply,List.length_replicate] using hh.tidy.polyBounded_length
  have hl : PolyBounded (fun x=> (inputEncoding x).length) (fun x : Input=>x.2.2.length) := by
    have hh : ComputableInPolyTime (fun x : Input=>x.2.2.length) inputEncoding encUnary := by fun_prop
    simpa only [encUnary_apply,List.length_replicate] using hh.tidy.polyBounded_length
  have hsum (l : List Nat) : l.sum≤(encList encUnary l).length := by
    induction l with
    | nil => simp
    | cons a l ih => simp only [length_encList,List.map_cons,List.sum_cons,encUnary_apply,List.length_replicate] at *; omega
  have hs : PolyBounded (fun x=> (inputEncoding x).length) (fun x : Input=>x.2.2.sum) := by
    have hh : ComputableInPolyTime (fun x : Input=>x.2.2) inputEncoding (encList encUnary) := by fun_prop
    exact hh.tidy.polyBounded_length.mono (fun x=>hsum x.2.2)
  have hb := ((he.add ((PolyBounded.const 8).mul hf)).add (.const 8)).mul (.const 2)
  exact (((PolyBounded.const 2).mul hf).add (.const 1)).add
    ((hl.add hb).mul (((PolyBounded.const 2).mul (hs.add hb)).add (.const 1)))

theorem list_encoding_bound (l : List Nat) (B : Nat) (h : ∀t∈l,t≤B) :
    (encList encUnary l).length≤l.length*(2*B+1) := by
  rw [length_encList]
  calc
    _ ≤ (l.map (fun _ => 2*B+1)).sum := List.sum_le_sum (by
      intro t ht
      simp only [encUnary_apply,List.length_replicate]
      have := h t ht
      omega)
    _ = _ := by simp

theorem state_encoding_bound (x : Input) (k : Nat) (hk : k≤fuel x) :
    (stateEncoding (state x k)).length≤runtimeBound x := by
  have hl : (state x k).2.length≤lengthBound x := by
    have hh := state_length_bound x k
    unfold lengthBound
    omega
  have he : ∀t∈(state x k).2,t≤entryBound x := by
    intro t ht
    have hh := state_entries_bound x k t ht
    unfold entryBound
    omega
  have hh := list_encoding_bound (state x k).2 (entryBound x) he
  have hm := Nat.mul_le_mul_right (2*entryBound x+1) hl
  simp only [stateEncoding,length_encPair,encUnary_apply,List.length_replicate,state_index]
  unfold runtimeBound
  omega

theorem state_polytime : ComputableInPolyTime (fun x : Input => state x (fuel x)) inputEncoding stateEncoding := by
  apply ComputableInPolyTime.of_tidy
  apply ComputableTidilyInPolyTime.iterateWith
    (show ComputableTidilyInPolyTime (fun x : Input=>x) inputEncoding inputEncoding from .id')
    (show ComputableInPolyTime fuel inputEncoding encUnary by unfold fuel; fun_prop).tidy
    (show ComputableInPolyTime (fun x : Input=>(0,x.2.2)) inputEncoding stateEncoding by fun_prop).tidy
    step_polytime.tidy
  · exact runtimeBound_polybounded
  · exact state_encoding_bound

theorem compile_polytime : ComputableInPolyTime EncodedRegularizerRotation.compile inputEncoding (encList encUnary) :=
  (ComputableInPolyTime.snd encUnary (encList encUnary)).comp state_polytime

#print axioms compile_polytime
end SourceCountingReduction.EncodedRegularizerRotationRuntime
