import GluonHardness.ActualClassedRecovery
import GluonHardness.EncodedHistogramEnumerationRuntime

namespace SourceCountingReduction.ActualClassedRecoveryRuntime
open Turing.MultiTapeTM ActualClassedRecovery RationalInterpolationRuntime IntegerCoefficientRuntime
abbrev sevenEncoding {α : Type} (enc : α ↪ List Bool) :=
  encPair enc (encPair enc (encPair enc (encPair enc (encPair enc (encPair enc enc)))))
abbrev inputEncoding := encPair (encPair encUnary (sevenEncoding fractionEncoding)) (encList fractionEncoding)
attribute [local fun_prop] coefficient_polytime
set_option maxHeartbeats 1000000

@[fun_prop] theorem box_polytime : ComputableInPolyTime box encUnary (encList (sevenEncoding encUnary)) := by
  unfold box
  simp only [SProd.sprod,List.product]
  fun_prop

@[fun_prop] theorem exponent_polytime : ComputableInPolyTime
    (fun x : Nat × Seven Nat => exponent x.1 x.2)
    (encPair encUnary (sevenEncoding encUnary)) encUnary := by
  unfold exponent
  simp only [pow_succ,pow_zero]
  fun_prop

@[fun_prop] theorem powerFraction_polytime : ComputableInPolyTime
    (fun x : Fraction × Nat => powerFraction x.1 x.2) (encPair fractionEncoding encUnary) fractionEncoding := by
  unfold powerFraction
  fun_prop

@[fun_prop] theorem monomial_polytime : ComputableInPolyTime
    (fun x : Seven Fraction × Seven Nat => monomial x.1 x.2)
    (encPair (sevenEncoding fractionEncoding) (sevenEncoding encUnary)) fractionEncoding := by
  unfold monomial
  fun_prop

@[fun_prop] theorem sampleCount_polytime : ComputableInPolyTime sampleCount encUnary encUnary := by
  unfold sampleCount
  simp only [pow_succ,pow_zero]
  fun_prop

@[fun_prop] theorem node_polytime : ComputableInPolyTime node encUnary encIntBin := by
  unfold node
  fun_prop

@[fun_prop] theorem scaled_polytime : ComputableInPolyTime
    (fun x : Nat × Fraction => scaled x.1 x.2) (encPair encUnary fractionEncoding) fractionEncoding := by
  unfold scaled
  fun_prop

@[fun_prop] theorem samples_polytime : ComputableInPolyTime
    (fun x : Nat × List Fraction => samples x.1 x.2)
    (encPair encUnary (encList fractionEncoding)) (encList sampleEncoding) := by
  unfold samples
  apply ComputableInPolyTime.mapWithInput (encA := encPair encUnary fractionEncoding)
  · fun_prop
  · fun_prop

@[fun_prop] theorem term_polytime : ComputableInPolyTime
    (fun x : Input × Seven Nat => term x.1 x.2)
    (encPair inputEncoding (sevenEncoding encUnary)) fractionEncoding := by
  unfold term
  fun_prop

theorem terms_polytime : ComputableInPolyTime terms inputEncoding (encList fractionEncoding) := by
  unfold terms
  apply ComputableInPolyTime.mapWithInput (encA := sevenEncoding encUnary)
  · fun_prop
  · exact term_polytime

theorem recover_polytime : ComputableInPolyTime recover inputEncoding fractionEncoding := by
  apply (sumFractions_polytime.comp terms_polytime).of_enc_eq
  intro x
  rfl

#print axioms box_polytime
#print axioms monomial_polytime
#print axioms samples_polytime
#print axioms term_polytime
#print axioms recover_polytime
end SourceCountingReduction.ActualClassedRecoveryRuntime
