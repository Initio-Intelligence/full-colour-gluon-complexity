import GluonHardness.ActualClassedBox
import GluonHardness.ClassedWeightEvaluation

namespace SourceCountingReduction.ActualClassedRecoverySemantics
open ActualClassedRecovery RationalInterpolationRuntime IntegerCoefficientRuntime GaussianRecoveryRuntime
open scoped BigOperators
set_option maxHeartbeats 2000000

theorem scaled_value (e : Nat) (q : Fraction) : value (scaled e q)=(64 : Rat)^e*value q := by
  simp [scaled,value,EncodedHistogramEnumeration.power]
  ring

theorem node_value (i : Nat) : (node i : Rat)=ClassedSubdivision.node i := by
  simp [node,EncodedHistogramEnumeration.power,ClassedSubdivision.node]

theorem nodes_injective (e : Nat) : Function.Injective (fun i : Fin (sampleCount e) => node i.val) := by
  intro i j h
  apply Fin.ext
  apply ClassedSubdivision.node_injective
  simpa only [node_value] using congrArg (fun a : Int => (a : Rat)) h

theorem samples_ofFn (e : Nat) (ys : Fin (sampleCount e) → Fraction) :
    samples e (List.ofFn ys)=List.ofFn (fun i => (node i.val,scaled e (ys i))) := by
  unfold samples
  have hh : (List.range (sampleCount e)).zip (List.ofFn ys)=List.ofFn (fun i => (i.val,ys i)) := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp
  rw [hh,List.map_ofFn]
  rfl

theorem interpolant_eq (e : Nat) (ys : Fin (sampleCount e) → Fraction) (hy : ∀ i,(ys i).2≠0) :
    interpolant (samples e (List.ofFn ys))=
      ClassedWeightEvaluation.interpolateCounts e (fun i => value (ys i)) := by
  have hs := GaussianRecoveryFunctional.samples_own_interpolant
    (by unfold sampleCount; omega : 0<sampleCount e) (fun i : Fin (sampleCount e) => node i.val)
    (fun i => scaled e (ys i)) (nodes_injective e) hy
  have hp : GaussianRecoveryFunctional.rationalFunctional (fun i : Fin (sampleCount e) => node i.val)
      (fun i => scaled e (ys i))=ClassedWeightEvaluation.interpolateCounts e (fun i => value (ys i)) := by
    simp only [sampleCount,GaussianRecoveryFunctional.rationalFunctional,node_value,scaled_value,
      ClassedWeightEvaluation.interpolateCounts]
    rfl
  rw [hp] at hs
  change GaussianInterpolationRuntime.SamplesFor
    (List.ofFn (fun i => (node i.val,scaled e (ys i)))) _ at hs
  rw [←samples_ofFn] at hs
  apply Polynomial.ext
  intro k
  rw [←coefficient_interpolant k _ hs.denominators]
  exact coefficient_correct k _ hs.nodup hs.distinct hs.denominators _
    (lt_of_le_of_lt (Polynomial.degree_le_natDegree) (by exact_mod_cast hs.degree)) hs.values

theorem recover_functional (x : Input) (hz : ∀ i,(coords x.1.2 i).2≠0)
    (hy : ∀ y∈x.2,y.2≠0) :
    value (recover x)=∑ d : Fin 7 → Fin (x.1.1+1),
      (interpolant (samples x.1.1 x.2)).coeff (∑ i : Fin 7,(x.1.1+1)^i.val*(d i).val)*
        ∏ i : Fin 7,value (coords x.1.2 i)^(d i).val := by
  rw [recover,sumFractions_correct _ (terms_valid x hz hy)]
  simp only [terms,List.map_map,Function.comp_def,term,mulFraction_value]
  simp_rw [coefficient_interpolant _ _ (samples_valid _ _ hy),monomial_value,exponent_eq]
  exact box_sum (x.1.1+1) (fun ds =>
    (interpolant (samples x.1.1 x.2)).coeff (∑ i : Fin 7,(x.1.1+1)^i.val*ds i)*
      ∏ i : Fin 7,value (coords x.1.2 i)^ds i)

/-- Arbitrary valid rational samples, without an exact-polynomial premise. -/
theorem recover_decodeCounts (e : Nat) (z : Seven Fraction)
    (ys : Fin (sampleCount e) → Fraction) (hz : ∀ i,(coords z i).2≠0) (hy : ∀ i,(ys i).2≠0) :
    value (recover ((e,z),List.ofFn ys))=
      ClassedWeightEvaluation.decodeCounts e (fun i => value (coords z i)) (fun i => value (ys i)) := by
  rw [recover_functional _ hz (by intro q hq; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq; exact hy i)]
  rw [interpolant_eq e ys hy]
  rfl

theorem recover_class_polynomial {v e : Nat} (g : SubdivisionInterpolation.EdgeList v e)
    (classes : Fin e → Fin 7) (he : 0<e) (z : Seven Fraction)
    (ys : Fin (sampleCount e) → Fraction) (hz : ∀ i,(coords z i).2≠0) (hy : ∀ i,(ys i).2≠0)
    (hcounts : ∀ i,value (ys i)=(ClassedSubdivision.count g classes (e+1) (i.val+1) : Rat)) :
    value (recover ((e,z),List.ofFn ys))=
      MvPolynomial.eval (fun i => value (coords z i)) (ClassedWeightEvaluation.classPolynomial g classes) := by
  rw [recover_decodeCounts e z ys hz hy]
  have hc : (fun i : Fin (e*(e+1)^6+1) => value (ys i))=
      (fun i => (ClassedSubdivision.count g classes (e+1) (i.val+1) : Rat)) := funext hcounts
  rw [hc]
  exact ClassedWeightEvaluation.decode_counts_correct g classes he _

#print axioms scaled_value
#print axioms node_value
#print axioms nodes_injective
#print axioms samples_ofFn
#print axioms interpolant_eq
#print axioms recover_functional
#print axioms recover_decodeCounts
#print axioms recover_class_polynomial
end SourceCountingReduction.ActualClassedRecoverySemantics
