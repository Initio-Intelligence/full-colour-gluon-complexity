import GluonHardness.RealSliceMetricPrecision
import GluonHardness.RealSliceDirectionControl

/-! Actual bounded natural interpolation nodes need no additional lattice or
coordinate-height assumptions for finite-energy metric-current access. -/
noncomputable section
namespace Color.RealSliceSamplePrecision
open FourGluonSeed SeedAngularCurrent RealSliceCurrent RealSliceDirectionControl
open RealSliceChannelUnits RealSlicePhysicalBasis RealSliceMetricPrecision MultiSoftAmplitudePrecision

theorem sample_error (parentZ parentW : ∀ j : ℕ, Fin 4 ⊕ Fin j)
    (m j J s B L k : ℕ) (hj : j ≤ J) (hs : s ≤ B)
    (hl : PolynomialCurrentPath.Legal (Zpath hardZ hardW parentZ parentW j)
      (Wpath hardZ hardW parentZ parentW j) m s)
    (hk : L+precisionGuard m (directionGuard m J B) 0 ≤ k) :
    ‖(sample (softDirections parentZ parentW j s m) (softBasis parentZ parentW j s m)
      ((1/2 : ℝ)^k) : ℂ)-
      Matrix.trace (PolynomialCurrentPath.metric (Zpath hardZ hardW parentZ parentW j)
        (Wpath hardZ hardW parentZ parentW j) seed (s : ℂ) m)‖ ≤ (1/2 : ℝ)^L := by
  apply metric_error_dyadic parentZ parentW j s m (directionGuard m J B) L k
    (by simpa using hl)
  · simpa using actual_direction_bound parentZ parentW m j J s B hj hs
  · simpa using actual_quarter_integral parentZ parentW m j J s B hj hs
  · exact hk

#print axioms sample_error
end Color.RealSliceSamplePrecision
