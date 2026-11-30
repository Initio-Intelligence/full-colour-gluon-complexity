import GluonHardness.LegalNodeScanRuntime
import GluonHardness.EncodedParentCoordinates
import Complexity.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration

/-! Bounded ancestry computation for finite earlier-parent schedules. -/
namespace SourceCountingReduction.ParentCoordinateRuntime
open Turing.MultiTapeTM
set_option maxHeartbeats 2000000
abbrev parentEncoding := encList encUnary
abbrev ancestryEncoding := encPair parentEncoding (encPair encUnary encUnary)

abbrev step := EncodedParentCoordinates.step
abbrev ancestor := EncodedParentCoordinates.ancestor

 theorem step_le (parents : List ℕ) (a : ℕ) : step parents a≤a :=
  EncodedParentCoordinates.step_le parents a

 theorem ancestor_le (parents : List ℕ) (a fuel : ℕ) : ancestor parents a fuel≤a :=
  EncodedParentCoordinates.ancestor_le parents a fuel

@[fun_prop] theorem step_polytime : ComputableInPolyTime
    (fun p : List ℕ × ℕ => step p.1 p.2) (encPair parentEncoding encUnary) encUnary := by
  unfold step EncodedParentCoordinates.step
  fun_prop

@[fun_prop] theorem ancestor_polytime : ComputableInPolyTime
    (fun p : List ℕ × (ℕ × ℕ) => ancestor p.1 p.2.1 p.2.2) ancestryEncoding encUnary := by
  have hp : ComputableInPolyTime (fun p : List ℕ × (ℕ × ℕ) => p.1)
      ancestryEncoding parentEncoding := by fun_prop
  have ha : ComputableInPolyTime (fun p : List ℕ × (ℕ × ℕ) => p.2.1)
      ancestryEncoding encUnary := by fun_prop
  have hf : ComputableInPolyTime (fun p : List ℕ × (ℕ × ℕ) => p.2.2)
      ancestryEncoding encUnary := by fun_prop
  exact .of_tidy (ComputableTidilyInPolyTime.iterateWith hp.tidy hf.tidy ha.tidy step_polytime.tidy
    ha.tidy.polyBounded_length (fun p i _ => by
      simp only [encUnary_apply,List.length_replicate]
      exact ancestor_le p.1 p.2.1 i))

 theorem step_lt (parents : List ℕ) (a : ℕ) (ha : 4≤a) : step parents a<a :=
  EncodedParentCoordinates.step_lt parents a ha

 theorem ancestor_hard (parents : List ℕ) (a : ℕ) : ancestor parents a a<4 := by
  have h : ∀ fuel a, a<fuel+4 → ancestor parents a fuel<4 := by
    intro fuel
    induction fuel with
    | zero => intro a ha; exact ha
    | succ fuel ih =>
      intro a ha
      change (step parents)^[fuel+1] a<4
      rw [Function.iterate_succ_apply]
      apply ih
      by_cases hsmall : a<4
      · simp [step,EncodedParentCoordinates.step,hsmall]; omega
      · have hd := step_lt parents a (by omega); omega
  exact h a a (by omega)

abbrev termEncoding := encPair encIntBin encUnary

@[fun_prop] theorem hardRe_polytime : ComputableInPolyTime EncodedParentCoordinates.hardRe
    encUnary encIntBin := by unfold EncodedParentCoordinates.hardRe; fun_prop

@[fun_prop] theorem hardIm_polytime : ComputableInPolyTime EncodedParentCoordinates.hardIm
    encUnary encIntBin := by unfold EncodedParentCoordinates.hardIm; fun_prop

@[fun_prop] theorem realTerms_polytime : ComputableInPolyTime
    (fun p : List ℕ × ℕ => EncodedParentCoordinates.realTerms p.1 p.2)
    (encPair parentEncoding encUnary) (encList termEncoding) := by
  unfold EncodedParentCoordinates.realTerms
  fun_prop

@[fun_prop] theorem imagTerms_polytime : ComputableInPolyTime
    (fun p : List ℕ × ℕ => EncodedParentCoordinates.imagTerms p.1 p.2)
    (encPair parentEncoding encUnary) (encList termEncoding) := by
  unfold EncodedParentCoordinates.imagTerms
  fun_prop

@[fun_prop] theorem evalTerms_polytime : ComputableInPolyTime
    (fun p : List (ℤ × ℕ) × ℤ => EncodedParentCoordinates.evalTerms p.1 p.2)
    (encPair (encList termEncoding) encIntBin) encIntBin := by
  unfold EncodedParentCoordinates.evalTerms
  fun_prop

abbrev gaussianEncoding := encPair encIntBin encIntBin
abbrev coordinateEncoding := encPair parentEncoding (encPair encUnary encIntBin)
abbrev legalityEncoding := encPair (encPair parentEncoding parentEncoding) (encPair encUnary encIntBin)
abbrev innerEncoding := encPair legalityEncoding encIntBin

@[fun_prop] theorem coordinate_polytime : ComputableInPolyTime
    (fun p : List ℕ × (ℕ × ℤ) => EncodedParentCoordinates.coordinate p.1 p.2.1 p.2.2)
    coordinateEncoding gaussianEncoding := by
  unfold EncodedParentCoordinates.coordinate
  fun_prop

@[fun_prop] theorem outerLegal_polytime : ComputableInPolyTime
    (fun p : (List ℕ × List ℕ) × (ℕ × ℤ) =>
      EncodedParentCoordinates.outerLegal p.1.1 p.1.2 p.2.1 p.2.2)
    legalityEncoding encBool := by
  unfold EncodedParentCoordinates.outerLegal
  apply ComputableInPolyTime.of_tidy
  apply ComputableTidilyInPolyTime.allWithInput (encA := encUnary)
  · fun_prop
  · apply ComputableTidilyInPolyTime.allWithInput (encA := encUnary)
    · fun_prop
    · apply ComputableInPolyTime.tidy
      simp only [ne_eq,Prod.ext_iff,not_and_or,Bool.decide_or,decide_not]
      fun_prop

@[fun_prop] theorem sliceCoordinate_polytime : ComputableInPolyTime
    (fun p : ((List ℕ × List ℕ) × (ℕ × ℤ)) × ℤ =>
      EncodedParentCoordinates.sliceCoordinate p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2)
    innerEncoding gaussianEncoding := by
  unfold EncodedParentCoordinates.sliceCoordinate
  fun_prop

@[fun_prop] theorem innerLegal_polytime : ComputableInPolyTime
    (fun p : ((List ℕ × List ℕ) × (ℕ × ℤ)) × ℤ =>
      EncodedParentCoordinates.innerLegal p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2)
    innerEncoding encBool := by
  unfold EncodedParentCoordinates.innerLegal
  apply ComputableInPolyTime.of_tidy
  apply ComputableTidilyInPolyTime.allWithInput (encA := encUnary)
  · fun_prop
  · apply ComputableTidilyInPolyTime.allWithInput (encA := encUnary)
    · fun_prop
    · apply ComputableInPolyTime.tidy
      simp only [ne_eq,Prod.ext_iff,not_and_or,Bool.decide_or,decide_not]
      unfold EncodedParentCoordinates.sliceCoordinate
      fun_prop

abbrev nodeEncoding := encPair (encPair parentEncoding parentEncoding) encUnary

theorem outerNodes_polytime : ComputableInPolyTime
    (fun p : (List ℕ × List ℕ) × ℕ => EncodedParentCoordinates.outerNodes p.1.1 p.1.2 p.2)
    nodeEncoding (encList encUnary) := by
  have hc : ComputableInPolyTime (fun p : (List ℕ × List ℕ) × ℕ => EncodedParentCoordinates.outerCount p.2)
      nodeEncoding encUnary := by unfold EncodedParentCoordinates.outerCount; fun_prop
  have hl : ComputableInPolyTime (fun p : (List ℕ × List ℕ) × ℕ =>
      List.range (2*EncodedParentCoordinates.outerCount p.2+1)) nodeEncoding (encList encUnary) := by fun_prop
  have ht : ComputableInPolyTime (fun p : ((List ℕ × List ℕ) × ℕ) × ℕ =>
      EncodedParentCoordinates.outerLegal p.1.1.1 p.1.1.2 p.1.2 (p.2 : ℤ))
      (encPair nodeEncoding encUnary) encBool := by
    exact outerLegal_polytime.comp (show ComputableInPolyTime (fun p : ((List ℕ × List ℕ) × ℕ) × ℕ =>
      ((p.1.1.1,p.1.1.2),(p.1.2,(p.2 : ℤ)))) (encPair nodeEncoding encUnary) legalityEncoding from by fun_prop)
  exact ComputableInPolyTime.of_tidy ((ComputableTidilyInPolyTime.takeUnary encUnary).comp
    ((ComputableInPolyTime.filterWithInput hl ht).prod hc).tidy)

theorem innerNodes_polytime : ComputableInPolyTime
    (fun p : (List ℕ × List ℕ) × (ℕ × ℤ) => EncodedParentCoordinates.innerNodes p.1.1 p.1.2 p.2.1 p.2.2)
    legalityEncoding (encList encUnary) := by
  have hc : ComputableInPolyTime (fun p : (List ℕ × List ℕ) × (ℕ × ℤ) => EncodedParentCoordinates.innerCount p.2.1)
      legalityEncoding encUnary := by unfold EncodedParentCoordinates.innerCount; fun_prop
  have hl : ComputableInPolyTime (fun p : (List ℕ × List ℕ) × (ℕ × ℤ) =>
      List.range (2*EncodedParentCoordinates.innerCount p.2.1+1)) legalityEncoding (encList encUnary) := by fun_prop
  have ht : ComputableInPolyTime (fun p : ((List ℕ × List ℕ) × (ℕ × ℤ)) × ℕ =>
      EncodedParentCoordinates.innerLegal p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 (p.2 : ℤ))
      (encPair legalityEncoding encUnary) encBool := by
    exact innerLegal_polytime.comp (show ComputableInPolyTime (fun p : ((List ℕ × List ℕ) × (ℕ × ℤ)) × ℕ =>
      (p.1,(p.2 : ℤ))) (encPair legalityEncoding encUnary) innerEncoding from by fun_prop)
  exact ComputableInPolyTime.of_tidy ((ComputableTidilyInPolyTime.takeUnary encUnary).comp
    ((ComputableInPolyTime.filterWithInput hl ht).prod hc).tidy)

#print axioms outerNodes_polytime
#print axioms innerNodes_polytime
#print axioms coordinate_polytime
#print axioms outerLegal_polytime
#print axioms sliceCoordinate_polytime
#print axioms innerLegal_polytime
#print axioms realTerms_polytime
#print axioms imagTerms_polytime
#print axioms evalTerms_polytime
#print axioms ancestor_polytime
#print axioms ancestor_hard
end SourceCountingReduction.ParentCoordinateRuntime
