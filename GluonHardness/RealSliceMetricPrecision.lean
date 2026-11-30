import GluonHardness.MultiSoftOrderedPrecision
import GluonHardness.RealSliceOrderedMetric
import GluonHardness.RealSlicePhysicalBasisBound
import GluonHardness.SeedMassBound

/-! Quantitative access to the existing metric-current samples through the
literal complete tree norm and its fixed seed normalization. -/
noncomputable section
namespace Color.RealSliceMetricPrecision
open FourGluonSeed RealSliceChannelUnits RealSlicePhysicalBasis RealSliceOrderedMetric
open SeedAngularCurrent RealSliceCurrent MultiSoftAmplitudePrecision MultiSoftRecoil MultiSoftPolynomial

def sample {m : ℕ} (q : Fin m → R4) (E : Fin m → Fin 2 → R4) (t : ℝ) : ℝ :=
  t^(m*(m+1))*TreeInclusiveObservable.squaredNorm (fullMomenta q (diagonalEnergy t))
    (fullPolarizations q E (diagonalEnergy t)) 0 / mass

theorem rescale_error (f o δ : ℝ) (z : ℂ) (hδ : 0 ≤ δ)
    (hz : (o : ℂ)=(mass : ℂ)*z) (he : |f-o| ≤ δ) :
    ‖((f/mass : ℝ) : ℂ)-z‖ ≤ δ := by
  have hm : (mass : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt mass_pos
  have hid : ((f/mass : ℝ) : ℂ)-z=(((f-o)/mass : ℝ) : ℂ) := by
    push_cast
    field_simp
    linear_combination hz
  rw [hid,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos mass_pos,div_eq_mul_inv]
  have h := mul_le_mul he SeedMassBound.mass_inverse_le_one (inv_nonneg.mpr mass_pos.le) hδ
  simpa using h

theorem metric_error_dyadic (parentZ parentW : ∀ j : ℕ, Fin 4 ⊕ Fin j)
    (u : ℂ) (s : ℝ) (m g L k : ℕ)
    (hl : PolynomialCurrentPath.Legal (Zpath hardZ hardW parentZ parentW u)
      (Wpath hardZ hardW parentZ parentW u) m s)
    (hbound : ∀ i μ, |softDirections parentZ parentW u s m i μ| ≤ (2 : ℝ)^g)
    (hqi : ∀ i μ, ∃ z : ℤ, (4 : ℝ)*softDirections parentZ parentW u s m i μ=(z : ℝ))
    (hk : L+precisionGuard m g 0 ≤ k) :
    ‖(sample (softDirections parentZ parentW u s m) (softBasis parentZ parentW u s m)
      ((1/2 : ℝ)^k) : ℂ)-
      Matrix.trace (PolynomialCurrentPath.metric (Zpath hardZ hardW parentZ parentW u)
        (Wpath hardZ hardW parentZ parentW u) seed (s : ℂ) m)‖ ≤ (1/2 : ℝ)^L := by
  have hh := MultiSoftOrderedPrecision.ordered_error_dyadic (softDirections parentZ parentW u s m)
    (separation parentZ parentW u s m hl) (softBasis parentZ parentW u s m) g 0 L k hbound
    (by intro i a μ; simpa using RealSlicePhysicalBasisBound.softBasis_coordinate parentZ parentW u s m i a μ)
    hqi (softBasis_transverse parentZ parentW u s m) hk
  exact rescale_error _ _ _ _ (by positivity)
    (orderedSquaredNorm_eq_metric_trace parentZ parentW u s hl) hh

#print axioms rescale_error
#print axioms metric_error_dyadic
end Color.RealSliceMetricPrecision
