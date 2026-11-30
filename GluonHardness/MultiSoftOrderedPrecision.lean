import GluonHardness.MultiSoftErrorLimit
import GluonHardness.MultiSoftAmplitudePrecision

/-! Explicit finite precision for the full ordered inclusive soft observable. -/
noncomputable section
namespace Color.MultiSoftOrderedPrecision
open FourGluonSeed MultiSoftAmplitudeError MultiSoftAmplitudePrecision MultiSoftRecoil MultiSoftPolynomial

theorem ordered_error_dyadic {m : ℕ} (q : Fin m → R4)
    (hq : MultiSoftChannelUnits.DirectionSeparation q) (E : Fin m → Fin 2 → R4)
    (g b L k : ℕ) (hbound : ∀ i μ, |q i μ| ≤ (2 : ℝ)^g)
    (hE : ∀ i a μ, |E i a μ| ≤ (2 : ℝ)^b)
    (hqi : ∀ i μ, ∃ z : ℤ, (4 : ℝ)*q i μ=(z : ℝ))
    (htrans : ∀ i a, dot (q i) (E i a)=0)
    (hk : L+precisionGuard m g b ≤ k) :
    |((1/2 : ℝ)^k)^(m*(m+1))*TreeInclusiveObservable.squaredNorm
      (fullMomenta q (diagonalEnergy ((1/2 : ℝ)^k)))
      (fullPolarizations q E (diagonalEnergy ((1/2 : ℝ)^k))) 0-
      MultiSoftInclusiveLimit.orderedSquaredNorm q E| ≤ (1/2 : ℝ)^L := by
  have hh := full_error_dyadic q hq E g b L k hbound hE hqi hk
  rw [MultiSoftErrorLimit.normalization_square,
    MultiSoftErrorLimit.reference_eq_ordered q hq E (2^g) (2^b) (by positivity) (by positivity)
      hbound hE hqi htrans] at hh
  exact hh

#print axioms ordered_error_dyadic
end Color.MultiSoftOrderedPrecision
