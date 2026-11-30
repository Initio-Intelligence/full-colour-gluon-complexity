import GluonHardness.DualMomentRecovery
import GluonHardness.GadgetSelection

namespace Color.GadgetSelection
open Polynomial
open scoped BigOperators

/-- The dual interpolation polynomial replaces inverse-matrix postprocessing
on arbitrary supplied (possibly noisy) moments. -/
theorem recoverHardTensor_dual (m : ℕ) (y : Fin (queryCount m) → ℝ)
    (p : ℝ[X]) (hp : p.natDegree < queryCount m)
    (he : ∀ j, p.eval (histogramBases m j) =
      (if (histogramEnumeration m j).val.h1=0 then 1 else 0)/histogramBases m j) :
    (∑ i : Fin (queryCount m), p.coeff i*y i)=recoverHardTensor m y := by
  classical
  rw [dual_moment_recovery (histogramBases m) y
    (fun j => if (histogramEnumeration m j).val.h1=0 then 1 else 0)
    (histogramBases_injective m) (histogramBases_ne_zero m) p hp he]
  unfold recoverHardTensor
  rw [Finset.sum_filter]
  have h := (histogramEnumeration m).sum_comp (fun h =>
    if h.val.h1=0 then recoverPositiveMoments (histogramBases m) y
      ((histogramEnumeration m).symm h) else 0)
  simpa only [Equiv.symm_apply_apply,ite_mul,one_mul,zero_mul] using h

#print axioms recoverHardTensor_dual
end Color.GadgetSelection
