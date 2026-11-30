import GluonHardness.ActualColoringPostprocessing
import GluonHardness.ActualHistogramRecoveryRuntime
import GluonHardness.EncodedColoringRoundingRuntime
import Complexity.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

namespace SourceCountingReduction.ActualColoringPostprocessingRuntime
open Turing.MultiTapeTM ActualColoringPostprocessing RationalInterpolationRuntime
abbrev sampleInputEncoding := encPair (encPair encUnary encUnary) fractionEncoding
abbrev tensorInputEncoding := encPair encUnary (encList fractionEncoding)
abbrev inputEncoding := encPair (encPair encUnary encUnary) (encList fractionEncoding)
set_option maxHeartbeats 1000000

@[fun_prop] theorem queryVertices_polytime : ComputableInPolyTime
    (fun p : Nat × Nat => queryVertices p.1 p.2) (encPair encUnary encUnary) encUnary := by
  unfold queryVertices
  fun_prop

@[fun_prop] theorem scaleSample_polytime : ComputableInPolyTime
    (fun p : (Nat × Nat) × Fraction => scaleSample p.1.1 p.1.2 p.2)
    sampleInputEncoding fractionEncoding := by
  have hv := queryVertices_polytime.comp (show ComputableInPolyTime
    (fun p : (Nat × Nat) × Fraction => p.1) sampleInputEncoding (encPair encUnary encUnary) by fun_prop)
  have he : ComputableInPolyTime (fun p : (Nat × Nat) × Fraction => 6*p.1.1*(p.1.2+1))
      sampleInputEncoding encUnary := by fun_prop
  have hh := (ComputableInPolyTime.unary_div_const 2).comp hv
  have hp (a : Int) (f : (Nat × Nat) × Fraction → Nat)
      (hf : ComputableInPolyTime f sampleInputEncoding encUnary) :
      ComputableInPolyTime (fun p => EncodedHistogramEnumeration.power a (f p))
        sampleInputEncoding encIntBin := by
    apply (EncodedHistogramEnumerationRuntime.power_polytime.comp
      ((ComputableInPolyTime.const a).prod hf)).of_enc_eq
    intro p
    rfl
  have hn := ComputableInPolyTime.intBin_mul'
    (ComputableInPolyTime.intBin_mul' (hp 2 _ he) (hp 8 _ hv))
    (show ComputableInPolyTime (fun p : (Nat × Nat) × Fraction => p.2.1) sampleInputEncoding encIntBin by fun_prop)
  have hd := ComputableInPolyTime.intBin_mul'
    (ComputableInPolyTime.intBin_mul' (hp 3 _ hv) (hp 2 _ hh))
    (show ComputableInPolyTime (fun p : (Nat × Nat) × Fraction => p.2.2) sampleInputEncoding encIntBin by fun_prop)
  apply (hn.prod hd).of_enc_eq
  intro p
  rfl

theorem scaledSamples_polytime : ComputableInPolyTime
    (fun p : Nat × List Fraction => scaledSamples p.1 p.2)
    tensorInputEncoding (encList fractionEncoding) := by
  unfold scaledSamples
  apply ComputableInPolyTime.mapWithInput (encA := encPair encUnary fractionEncoding)
  · fun_prop
  · apply (scaleSample_polytime.comp (show ComputableInPolyTime
      (fun p : (Nat × List Fraction) × (Nat × Fraction) => ((p.1.1,p.2.1),p.2.2))
      (encPair tensorInputEncoding (encPair encUnary fractionEncoding)) sampleInputEncoding by fun_prop)).of_enc_eq
    intro p
    rfl

theorem tensorValue_polytime : ComputableInPolyTime
    (fun p : Nat × List Fraction => tensorValue p.1 p.2) tensorInputEncoding fractionEncoding := by
  have hm : ComputableInPolyTime (fun p : Nat × List Fraction => p.1) tensorInputEncoding encUnary := by fun_prop
  apply (ActualHistogramRecoveryRuntime.recover_polytime.comp (hm.prod scaledSamples_polytime)).of_enc_eq
  intro p
  rfl

theorem recover_polytime : ComputableInPolyTime
    (fun p : (Nat × Nat) × List Fraction => recover p.1.1 p.1.2 p.2) inputEncoding encIntBin := by
  have ht := tensorValue_polytime.comp (show ComputableInPolyTime
    (fun p : (Nat × Nat) × List Fraction => (p.1.1,p.2)) inputEncoding tensorInputEncoding by fun_prop)
  have hm : ComputableInPolyTime (fun p : (Nat × Nat) × List Fraction => p.1)
      inputEncoding (encPair encUnary encUnary) := by fun_prop
  apply (EncodedColoringRoundingRuntime.finalCount_polytime.comp (hm.prod ht)).of_enc_eq
  intro p
  rfl

#print axioms scaleSample_polytime
#print axioms tensorValue_polytime
#print axioms recover_polytime
end SourceCountingReduction.ActualColoringPostprocessingRuntime
