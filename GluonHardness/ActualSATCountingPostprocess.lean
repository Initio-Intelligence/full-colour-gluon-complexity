import GluonHardness.ActualCountingNormalizationSemantics
import GluonHardness.CountingIncidenceSource

/-! Native postprocessing from an integer sample list to the exact #SAT answer.
Correctness requires the explicit actual-network sample identity, which the
full physical compiler must still supply. No samples are computed by choice. -/
namespace SourceCountingReduction.ActualSATCountingPostprocess
open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open CountingProjectedNetwork CountingWheelPartition CountingNetworkSamples
set_option maxHeartbeats 1000000
abbrev Input := CNF Nat × List Nat
abbrev inputEncoding := encPair encCNF (encList encNat)

def parameters (φ : CNF Nat) : ActualCountingNormalization.Parameters :=
  ((ActualSATCubicCounting.compile φ).1,(ActualSATCubicCounting.compile φ).2.1.length,
    (ActualSATCubicCounting.compile φ).2.2)

def recover (x : Input) : Nat :=
  ActualSATCubicCounting.postprocess
    (x.1,ActualCountingNormalization.recover (parameters x.1,x.2))

@[fun_prop] theorem parameters_polytime : ComputableInPolyTime parameters encCNF
    ActualCountingNormalization.parametersEncoding := by
  have hp : ComputableInPolyTime
      (fun x : EncodedISRegularizer.Input => (x.1,x.2.1.length,x.2.2))
      ISRegularizerRuntime.inputEncoding ActualCountingNormalization.parametersEncoding := by
    fun_prop
  exact hp.comp ActualSATCubicCounting.compile_polytime

attribute [local irreducible] parameters ActualCountingNormalization.recover

@[fun_prop] theorem recover_polytime : ComputableInPolyTime recover inputEncoding encNat := by
  unfold recover
  apply ActualSATCubicCounting.postprocess_polytime.comp
  apply ComputableInPolyTime.prod
  · fun_prop
  · apply ActualCountingNormalization.recover_polytime.comp
    fun_prop

theorem recover_correct (φ : CNF Nat)
    (ι : (Fin (ActualSATCubicCounting.compile φ).2.1.length × Fin 2) ≃
      (Fin (ActualSATCubicCounting.compile φ).1 × Fin 3))
    (hl : ∀e,((ι (e,0)).1).val=((ActualSATCubicCounting.compile φ).2.1.get e).1)
    (hr : ∀e,((ι (e,1)).1).val=((ActualSATCubicCounting.compile φ).2.1.get e).2)
    (B : Boundary (ActualSATCubicCounting.compile φ).1 (ActualSATCubicCounting.compile φ).2.1.length)
    (hB : ∀v d,decide ((B v d).1=(B v d).2)=states v (ι d).1)
    (counts : List Nat)
    (hc : ∀i : Fin (2*(ActualSATCubicCounting.compile φ).2.1.length+1),
      (counts.getD i.val 0 : Rat)=sample B (ActualSATCubicCounting.compile φ).2.2 (i.val+1)) :
    recover (φ,counts)=SharpSAT φ := by
  unfold recover parameters
  rw [ActualCountingNormalization.recover_correct ι B hB _ counts hc,
    CountingIncidenceSource.count_eq _ ι hl hr]
  exact ActualSATCubicCounting.postprocess_correct φ

#print axioms parameters_polytime
#print axioms recover_polytime
#print axioms recover_correct
end SourceCountingReduction.ActualSATCountingPostprocess
