import GluonHardness.ActualMixerInterpolation
import GluonHardness.CountingWheelPartition

/-! Executed exact positive wheel/edge normalization. Parameters are unary;
integer powers and observed counts use binary encodings. The factor is computed
from the source sizes and selected-set size, never supplied by an oracle. -/
namespace SourceCountingReduction.ActualCountingNormalization
open Turing.MultiTapeTM RationalInterpolationRuntime
set_option maxHeartbeats 1000000
abbrev Parameters := Nat × Nat × Nat
abbrev parametersEncoding := encPair encUnary (encPair encUnary encUnary)

def normalizationFactor (x : Parameters) : Fraction :=
  ((List.replicate x.2.2 (16003008 : Int)).prod *
    (List.replicate (x.1-x.2.2) (15249024 : Int)).prod *
    (List.replicate (3*x.2.2) (1876833 : Int)).prod *
    (List.replicate (x.2.1-3*x.2.2) (242172 : Int)).prod,
    (List.replicate (3*x.2.2) (8 : Int)).prod)

abbrev Input := Parameters × List Nat
abbrev inputEncoding := encPair parametersEncoding (encList encNat)

def recover (x : Input) : Nat :=
  ActualMixerInterpolation.recoverNat ((2*x.1.2.1,x.2),normalizationFactor x.1)

@[fun_prop] theorem normalizationFactor_polytime :
    ComputableInPolyTime normalizationFactor parametersEncoding fractionEncoding := by
  unfold normalizationFactor
  fun_prop

attribute [local irreducible] normalizationFactor

@[fun_prop] theorem recover_polytime : ComputableInPolyTime recover inputEncoding encNat := by
  unfold recover
  apply ActualMixerInterpolation.recoverNat_polytime.comp
  fun_prop

theorem normalizationFactor_valid (x : Parameters) : (normalizationFactor x).2≠0 := by
  simp [normalizationFactor,List.prod_replicate]

theorem normalizationFactor_value (N M k : Nat) :
    value (normalizationFactor (N,M,k))=CountingWheelPartition.factor N M k := by
  simp only [normalizationFactor,List.prod_replicate,value,
    Int.cast_mul,Int.cast_pow,Int.cast_ofNat,CountingWheelPartition.factor]
  rw [div_pow]
  ring

theorem normalizationFactor_pos (x : Parameters) : 0<value (normalizationFactor x) := by
  rw [normalizationFactor_value]
  exact CountingWheelPartition.factor_pos _ _ _

#print axioms normalizationFactor_polytime
#print axioms recover_polytime
#print axioms normalizationFactor_value
end SourceCountingReduction.ActualCountingNormalization
