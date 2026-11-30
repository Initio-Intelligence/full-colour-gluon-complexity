import GluonHardness.RealSlicePhysicalBasis

/-! Uniform coordinate bounds for the actual real temporal polarization pair. -/
noncomputable section
namespace Color.RealSlicePhysicalBasisBound
open FourGluonSeed RealSlicePhysicalBasis

theorem temporal_unit_coordinate (v : R4) (ht : v 0=0) (hv : dot v v=-1)
    (μ : Fin 4) : |v μ| ≤ 1 := by
  have hs : v 1^2+v 2^2+v 3^2=1 := by
    simp only [dot,ht,zero_mul,zero_sub] at hv
    nlinarith
  fin_cases μ
  · simp [ht]
  · change |v 1| ≤ 1
    nlinarith [sq_abs (v 1),sq_nonneg (v 2),sq_nonneg (v 3),abs_nonneg (v 1)]
  · change |v 2| ≤ 1
    nlinarith [sq_abs (v 2),sq_nonneg (v 1),sq_nonneg (v 3),abs_nonneg (v 2)]
  · change |v 3| ≤ 1
    nlinarith [sq_abs (v 3),sq_nonneg (v 1),sq_nonneg (v 2),abs_nonneg (v 3)]

theorem basis_coordinate (z : ℂ) (a : Fin 2) (μ : Fin 4) : |basis z a μ| ≤ 1 := by
  apply temporal_unit_coordinate _ (basis_time z a)
  simpa using basis_orthonormal z a a

theorem softBasis_coordinate (parentZ parentW : ∀ k : ℕ, Fin 4 ⊕ Fin k)
    (u s : ℂ) (m : ℕ) (i : Fin m) (a : Fin 2) (μ : Fin 4) :
    |softBasis parentZ parentW u s m i a μ| ≤ 1 :=
  basis_coordinate _ a μ

#print axioms temporal_unit_coordinate
#print axioms basis_coordinate
#print axioms softBasis_coordinate
end Color.RealSlicePhysicalBasisBound
