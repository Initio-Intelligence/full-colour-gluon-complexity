import GluonHardness.EncodedHistogramEnumeration
import GluonHardness.GaussianRecoveryFunctional

namespace SourceCountingReduction.ActualHistogramRecovery
open RationalInterpolationRuntime IntegerCoefficientRuntime GaussianRecoveryRuntime
open EncodedHistogramEnumeration

/-- Coefficients of the literal dual interpolation polynomial, paired with the
    supplied positive-moment replies in increasing exponent order. -/
def terms (m : Nat) (ys : List Fraction) : List Fraction :=
  (((List.range (samples m).length).zip ys).map (fun a =>
    mulFraction (coefficient a.1 (samples m)) a.2))

def recover (m : Nat) (ys : List Fraction) : Fraction := sumFractions (terms m ys)

theorem terms_valid (m : Nat) (ys : List Fraction) (hy : ∀ y∈ys,y.2≠0) :
    ∀ t∈terms m ys,t.2≠0 := by
  intro t ht
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht
  apply mul_ne_zero
  · exact coefficient_den_ne_zero _ _ (samples_den_ne_zero m)
  · exact hy _ ((List.of_mem_zip ha).2)

theorem recover_valid (m : Nat) (ys : List Fraction) (hy : ∀ y∈ys,y.2≠0) :
    (recover m ys).2≠0 := GaussianInterpolationRuntime.sumFractions_den_ne_zero _ (terms_valid m ys hy)

theorem recover_functional (m : Nat) (ys : List Fraction) (hy : ∀ y∈ys,y.2≠0) :
    value (recover m ys)=
      (((List.range (samples m).length).zip ys).map (fun a =>
        (interpolant (samples m)).coeff a.1*value a.2)).sum := by
  rw [recover,sumFractions_correct _ (terms_valid m ys hy)]
  simp only [terms,List.map_map,Function.comp_def,mulFraction_value]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  rw [coefficient_interpolant _ _ (samples_den_ne_zero m)]

theorem recover_ofFn (m : Nat) (ys : Fin (samples m).length → Fraction)
    (hy : ∀ i,(ys i).2≠0) :
    value (recover m (List.ofFn ys))=
      ∑ i : Fin (samples m).length,(interpolant (samples m)).coeff i*value (ys i) := by
  rw [recover_functional m _ (by intro y hy'; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hy'; exact hy i)]
  have hz : (List.range (samples m).length).zip (List.ofFn ys)=
      List.ofFn (fun i : Fin (samples m).length => (i.val,ys i)) := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp
  rw [hz,List.map_ofFn,List.sum_ofFn]
  rfl

def node (m : Nat) (i : Fin (samples m).length) : Int := ((samples m).get i).1
def nodeValue (m : Nat) (i : Fin (samples m).length) : Fraction := ((samples m).get i).2

theorem samples_ofFn (m : Nat) :
    List.ofFn (fun i => (node m i,nodeValue m i))=samples m := by
  exact List.ofFn_get (samples m)

theorem node_injective (m : Nat) : Function.Injective (node m) := by
  have h := samples_nodes_nodup m
  rw [← samples_ofFn m,List.map_ofFn] at h
  exact List.nodup_ofFn.mp h

theorem sample_count_pos (m : Nat) : 0<(samples m).length := by
  have h : sample m (0,0,0,0)∈samples m := by
    apply List.mem_map.mpr
    exact ⟨(0,0,0,0),(mem_indices _ _).mpr (by simp [sumFour]),rfl⟩
  exact List.length_pos_of_mem h

noncomputable def dualPolynomial (m : Nat) : Polynomial Rat :=
  Lagrange.interpolate Finset.univ (fun i => (node m i : Rat)) (fun i => value (nodeValue m i))

theorem interpolant_eq_dual (m : Nat) : interpolant (samples m)=dualPolynomial m := by
  have hv : ∀ i,(nodeValue m i).2≠0 := fun i => samples_den_ne_zero m _ (List.get_mem _ i)
  have hs := GaussianRecoveryFunctional.samples_own_interpolant
    (sample_count_pos m) (node m) (nodeValue m) (node_injective m) hv
  change GaussianInterpolationRuntime.SamplesFor
    (List.ofFn (fun i => (node m i,nodeValue m i))) (dualPolynomial m) at hs
  rw [samples_ofFn] at hs
  apply Polynomial.ext
  intro k
  rw [← coefficient_interpolant k _ (samples_den_ne_zero m)]
  exact coefficient_correct k _ hs.nodup hs.distinct hs.denominators _
    (lt_of_le_of_lt (dualPolynomial m).degree_le_natDegree (by exact_mod_cast hs.degree)) hs.values

theorem recover_dual (m : Nat) (ys : Fin (samples m).length → Fraction)
    (hy : ∀ i,(ys i).2≠0) :
    value (recover m (List.ofFn ys))=
      ∑ i : Fin (samples m).length,(dualPolynomial m).coeff i*value (ys i) := by
  rw [recover_ofFn m ys hy,interpolant_eq_dual]

def histogramIndex (m : Nat) (i : Fin (samples m).length) : Color.Histogram.FixedTotal m :=
  histogramAt m (Fin.cast (samples_length m) i)

noncomputable def histogramEquiv (m : Nat) : Fin (samples m).length ≃ Color.Histogram.FixedTotal m :=
  (finCongr (samples_length m)).trans (indexEquiv m)

theorem histogramEquiv_apply (m : Nat) (i : Fin (samples m).length) :
    histogramEquiv m i=histogramIndex m i := rfl

theorem node_product (m : Nat) (i : Fin (samples m).length) :
    node m i=((histogramIndex m i).val.product : Int) := by
  rcases i with ⟨i,hi⟩
  simp [node,histogramIndex,histogramAt,samples,enumerate,List.get_eq_getElem,sample,base_eq]
  rfl

theorem node_value (m : Nat) (i : Fin (samples m).length) :
    value (nodeValue m i)=
      (if (histogramIndex m i).val.h1=0 then 1 else 0)/(node m i : Rat) := by
  rcases i with ⟨i,hi⟩
  simp [nodeValue,histogramIndex,histogramAt,samples,enumerate,List.get_eq_getElem,
    node,sample,histogram,value]
  rfl

theorem dualPolynomial_eval (m : Nat) (i : Fin (samples m).length) :
    (dualPolynomial m).eval (node m i : Rat)=
      (if (histogramIndex m i).val.h1=0 then 1 else 0)/(node m i : Rat) := by
  have hf : Function.Injective (fun i => (node m i : Rat)) :=
    Int.cast_injective.comp (node_injective m)
  exact (Lagrange.eval_interpolate_at_node _ hf.injOn (Finset.mem_univ i)).trans (node_value m i)

theorem dualPolynomial_degree (m : Nat) : (dualPolynomial m).natDegree<(samples m).length := by
  have hf : Function.Injective (fun i => (node m i : Rat)) :=
    Int.cast_injective.comp (node_injective m)
  have hd := Lagrange.degree_interpolate_lt (s := Finset.univ) (fun i => value (nodeValue m i)) hf.injOn
  simp only [Finset.card_univ,Fintype.card_fin] at hd
  by_cases hz : dualPolynomial m=0
  · simpa [hz] using sample_count_pos m
  · exact (Polynomial.natDegree_lt_iff_degree_lt hz).mpr hd

theorem recover_dual_of_length (m : Nat) {n : Nat} (hn : (samples m).length=n)
    (ys : Fin n → Fraction) (hy : ∀ i,(ys i).2≠0) :
    value (recover m (List.ofFn ys))=∑ i : Fin n,(dualPolynomial m).coeff i*value (ys i) := by
  subst n
  exact recover_dual m ys hy

#print axioms recover_dual_of_length

#print axioms node_product
#print axioms node_value
#print axioms dualPolynomial_eval
#print axioms dualPolynomial_degree

#print axioms recover_dual

#print axioms recover_ofFn

#print axioms recover_valid
#print axioms recover_functional
end SourceCountingReduction.ActualHistogramRecovery
