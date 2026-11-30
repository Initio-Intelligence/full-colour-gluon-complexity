import GluonHardness.ActualHistogramRecovery
import GluonHardness.HistogramDualRecovery

namespace SourceCountingReduction.ActualHistogramRecoverySemantics
open ActualHistogramRecovery EncodedHistogramEnumeration RationalInterpolationRuntime
open Color Color.GadgetSelection Polynomial

theorem count_eq (m : Nat) : (samples m).length=queryCount m := by
  rw [samples_length,enumerate_length]
  rfl

noncomputable def realDualPolynomial (m : Nat) : Polynomial Real :=
  (dualPolynomial m).map (algebraMap Rat Real)

theorem realDualPolynomial_degree (m : Nat) : (realDualPolynomial m).natDegree<queryCount m := by
  apply lt_of_le_of_lt Polynomial.natDegree_map_le
  rw [← count_eq]
  exact dualPolynomial_degree m

theorem realDualPolynomial_eval (m : Nat) (j : Fin (queryCount m)) :
    (realDualPolynomial m).eval (histogramBases m j)=
      (if (histogramEnumeration m j).val.h1=0 then 1 else 0)/histogramBases m j := by
  let i := (histogramEquiv m).symm (histogramEnumeration m j)
  have hh : histogramIndex m i=histogramEnumeration m j := by
    rw [← histogramEquiv_apply]
    exact Equiv.apply_symm_apply _ _
  have he := dualPolynomial_eval m i
  have hr := congrArg (algebraMap Rat Real) he
  rw [← Polynomial.eval_map_apply] at hr
  simpa [realDualPolynomial,node_product,hh,histogramBases] using hr

/-- Literal rational arithmetic agrees with the actual hard-tensor recovery
functional on arbitrary valid noisy replies, regardless of histogram ordering. -/
theorem recover_hardTensor (m : Nat) (ys : Fin (queryCount m) → Fraction)
    (hy : ∀ i,(ys i).2≠0) :
    (value (recover m (List.ofFn ys)) : Real)=
      recoverHardTensor m (fun i => (value (ys i) : Real)) := by
  have he := recover_dual_of_length m (count_eq m) ys hy
  have hr := congrArg (fun q : Rat => (q : Real)) he
  push_cast at hr
  calc
    _ = ∑ i : Fin (queryCount m),(realDualPolynomial m).coeff i*(value (ys i) : Real) := by
      simpa [realDualPolynomial,Polynomial.coeff_map] using hr
    _ = _ := recoverHardTensor_dual m _ _ (realDualPolynomial_degree m) (realDualPolynomial_eval m)

#print axioms count_eq
#print axioms realDualPolynomial_degree
#print axioms realDualPolynomial_eval
#print axioms recover_hardTensor
end SourceCountingReduction.ActualHistogramRecoverySemantics
