import GluonHardness.SharedPhysicalQuery
import GluonHardness.RationalInterpolationRuntime

/-! Polynomial-time implementation theorem for the identical Std-only source.
This file does not import or assume the separate analytic correctness theorem. -/
namespace SourceCountingReduction.SharedPhysicalQueryRuntime
open Turing.MultiTapeTM SharedPhysicalQuery
set_option maxHeartbeats 1000000

abbrev vecEncoding := encPair encIntBin (encPair encIntBin (encPair encIntBin encIntBin))
abbrev queryEncoding := encPair (encPair encIntBin (encList vecEncoding)) encUnary
abbrev inputEncoding := encPair (encPair encUnary (encList vecEncoding)) encUnary

@[fun_prop] theorem add_polytime : ComputableInPolyTime
    (fun p : Vec4 × Vec4 => SharedPhysicalQuery.add p.1 p.2) (encPair vecEncoding vecEncoding) vecEncoding := by
  unfold SharedPhysicalQuery.add
  fun_prop
@[fun_prop] theorem neg_polytime : ComputableInPolyTime SharedPhysicalQuery.neg vecEncoding vecEncoding := by
  unfold SharedPhysicalQuery.neg
  fun_prop
@[fun_prop] theorem scale_polytime : ComputableInPolyTime
    (fun p : Int × Vec4 => scale p.1 p.2) (encPair encIntBin vecEncoding) vecEncoding := by
  unfold scale
  fun_prop
@[fun_prop] theorem normSq_polytime : ComputableInPolyTime SharedPhysicalQuery.normSq vecEncoding encIntBin := by
  unfold SharedPhysicalQuery.normSq
  fun_prop
@[fun_prop] theorem powTwo_polytime : ComputableInPolyTime powTwo encUnary encIntBin := by
  unfold powTwo
  simp_rw [← List.prod_eq_foldl]
  fun_prop
@[fun_prop] theorem sumInts_polytime : ComputableInPolyTime sumInts (encList encIntBin) encIntBin := by
  unfold sumInts
  simp_rw [← List.sum_eq_foldl]
  exact ComputableInPolyTime.of_tidy ComputableTidilyInPolyTime.intBin_sum
@[fun_prop] theorem outgoing_polytime : ComputableInPolyTime
    (fun p : Int × List Vec4 => outgoingNumerator p.1 p.2) (encPair encIntBin (encList vecEncoding)) vecEncoding := by
  unfold outgoingNumerator
  fun_prop
@[fun_prop] theorem soft_polytime : ComputableInPolyTime
    (fun p : Nat × List Vec4 => softNumerators p.1 p.2) (encPair encUnary (encList vecEncoding)) (encList vecEncoding) := by
  unfold softNumerators
  fun_prop
@[fun_prop] theorem fromParts_polytime : ComputableInPolyTime
    (fun p : (Int × Vec4) × List Vec4 => fromParts p.1.1 p.1.2 p.2)
      (encPair (encPair encIntBin vecEncoding) (encList vecEncoding)) (encPair encIntBin (encList vecEncoding)) := by
  dsimp only [fromParts]
  fun_prop
attribute [local irreducible] powTwo softNumerators outgoingNumerator fromParts

@[fun_prop] theorem raw_polytime : ComputableInPolyTime
    (fun p : Nat × List Vec4 => raw p.1 p.2) (encPair encUnary (encList vecEncoding)) (encPair encIntBin (encList vecEncoding)) := by
  have hD : ComputableInPolyTime (fun p : Nat × List Vec4 => (4 : Int)*powTwo (p.1*p.2.length))
      (encPair encUnary (encList vecEncoding)) encIntBin := by fun_prop
  have hQ : ComputableInPolyTime
      (fun p : Nat × List Vec4 => outgoingNumerator ((4 : Int)*powTwo (p.1*p.2.length)) (softNumerators p.1 p.2))
      (encPair encUnary (encList vecEncoding)) vecEncoding :=
    by simpa only [Function.comp_def] using outgoing_polytime.comp (hD.prod soft_polytime)
  simpa only [raw,Function.comp_def] using fromParts_polytime.comp ((hD.prod hQ).prod soft_polytime)
@[fun_prop] theorem positive_polytime : ComputableInPolyTime positiveDenominator
    (encPair encIntBin (encList vecEncoding)) (encPair encIntBin (encList vecEncoding)) := by
  unfold positiveDenominator
  fun_prop

theorem compile_polytime : ComputableInPolyTime compile inputEncoding queryEncoding := by
  unfold compile
  fun_prop

#print axioms compile_polytime
end SourceCountingReduction.SharedPhysicalQueryRuntime
