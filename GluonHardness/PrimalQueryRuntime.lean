import GluonHardness.MedialTableRuntime
import GluonHardness.QueryFamilyRuntime
import GluonHardness.EncodedHistogramEnumerationRuntime
import GluonHardness.EncodedPrimalQueries
namespace SourceCountingReduction.PrimalQueryRuntime
open Turing.MultiTapeTM EncodedPrimalQueries SharedPhysicalQueryRuntime
abbrev inputEncoding := encPair encUnary (encList encUnary)
abbrev indexedEncoding := encPair inputEncoding encUnary
abbrev familyEncoding := encList (encList queryEncoding)
attribute [local fun_prop] QueryFamilyRuntime.compile_polytime
attribute [local irreducible] EncodedMedialTable.compile EncodedQueryFamily.compile
  EncodedPrimalQueries.word EncodedPrimalQueries.mix EncodedPrimalQueries.emissions
  EncodedPrimalQueries.energy EncodedPrimalQueries.precision EncodedPrimalQueries.parameters
  EncodedPrimalQueries.family
set_option maxHeartbeats 100000

@[fun_prop] theorem queryCount_polytime : ComputableInPolyTime queryCount encUnary encUnary := by
  unfold queryCount
  fun_prop
@[fun_prop] theorem scaleBits_polytime : ComputableInPolyTime scaleBits encUnary encUnary := by
  unfold scaleBits
  simp only [pow_succ,pow_zero]
  fun_prop
@[fun_prop] theorem wordPrecision_polytime : ComputableInPolyTime wordPrecision encUnary encUnary := by
  unfold wordPrecision
  simp only [pow_succ,pow_zero]
  fun_prop
@[fun_prop] theorem outerCount_polytime : ComputableInPolyTime outerCount encUnary encUnary := by
  unfold outerCount
  fun_prop
@[fun_prop] theorem innerCount_polytime : ComputableInPolyTime innerCount encUnary encUnary := by
  unfold innerCount
  fun_prop
@[fun_prop] theorem interpolationGuard_polytime : ComputableInPolyTime
    (fun x : Nat × Nat × Nat => interpolationGuard x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair encUnary encUnary)) encUnary := by
  unfold interpolationGuard
  fun_prop
@[fun_prop] theorem coordinateGuard_polytime : ComputableInPolyTime
    (fun x : Nat × Nat × Nat => coordinateGuard x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair encUnary encUnary)) encUnary := by
  unfold coordinateGuard
  fun_prop
@[fun_prop] theorem totalGuard_polytime : ComputableInPolyTime totalGuard encUnary encUnary := by
  unfold totalGuard
  fun_prop
@[fun_prop] theorem directionBits_polytime : ComputableInPolyTime directionBits encUnary encUnary := by
  unfold directionBits
  fun_prop
@[fun_prop] theorem softGuard_polytime : ComputableInPolyTime softGuard encUnary encUnary := by
  unfold softGuard
  simp only [pow_succ,pow_zero]
  fun_prop
@[fun_prop] theorem oracleGuard_polytime : ComputableInPolyTime oracleGuard encUnary encUnary := by
  unfold oracleGuard
  simp only [pow_succ,pow_zero]
  fun_prop
@[fun_prop] theorem sites_polytime : ComputableInPolyTime
    (fun x : Nat × Nat => sites x.1 x.2) (encPair encUnary encUnary) encUnary := by
  unfold sites
  fun_prop
@[fun_prop] theorem mixingGuard_polytime : ComputableInPolyTime
    (fun x : Nat × Nat => mixingGuard x.1 x.2) (encPair encUnary encUnary) encUnary := by
  unfold mixingGuard
  fun_prop
@[fun_prop] theorem word_polytime : ComputableInPolyTime
    (fun x : Input × Nat => word x.1 x.2) indexedEncoding ColoredWordRuntime.wordEncoding := by
  have hprep : ComputableInPolyTime (fun x : Input × Nat => (x.1.1,(x.2,x.1.2)))
      indexedEncoding MedialTableRuntime.inputEncoding := by fun_prop
  have h := MedialTableRuntime.compile_polytime.comp hprep
  simpa only [word,Function.comp_def] using h
@[fun_prop] theorem mix_polytime : ComputableInPolyTime
    (fun x : Input × Nat => mix x.1 x.2) indexedEncoding encUnary := by
  unfold mix
  fun_prop
@[fun_prop] theorem emissions_polytime : ComputableInPolyTime
    (fun x : Input × Nat => emissions x.1 x.2) indexedEncoding encUnary := by
  unfold emissions
  fun_prop
@[fun_prop] theorem energy_polytime : ComputableInPolyTime
    (fun x : Input × Nat => energy x.1 x.2) indexedEncoding encUnary := by
  unfold energy
  fun_prop
@[fun_prop] theorem precision_polytime : ComputableInPolyTime
    (fun x : Input × Nat => precision x.1 x.2) indexedEncoding encUnary := by
  unfold precision
  fun_prop
@[fun_prop] theorem parameters_polytime : ComputableInPolyTime
    (fun x : Input × Nat => parameters x.1 x.2) indexedEncoding QueryFamilyRuntime.inputEncoding := by
  unfold parameters
  fun_prop
@[fun_prop] theorem family_polytime : ComputableInPolyTime
    (fun x : Input × Nat => family x.1 x.2) indexedEncoding familyEncoding := by
  have h := QueryFamilyRuntime.compile_polytime.comp parameters_polytime
  simpa only [family,Function.comp_def] using h
@[fun_prop] theorem compile_polytime : ComputableInPolyTime compile inputEncoding (encList familyEncoding) := by
  unfold compile
  apply ComputableInPolyTime.of_tidy
  apply ComputableTidilyInPolyTime.mapWithInput (encA := encUnary)
  · exact (show ComputableInPolyTime (fun x : Input => List.range (queryCount x.1))
      inputEncoding (encList encUnary) by fun_prop).tidy
  · exact family_polytime.tidy
#print axioms queryCount_polytime
#print axioms softGuard_polytime
#print axioms oracleGuard_polytime
#print axioms parameters_polytime
#print axioms compile_polytime
end SourceCountingReduction.PrimalQueryRuntime
