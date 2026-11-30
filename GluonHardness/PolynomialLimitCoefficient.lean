import GluonHardness.CurrentSelectedDenominator
import Mathlib.Algebra.Polynomial.Inductions

/-! Extract an exact polynomial coefficient from a finite punctured rational limit. -/
noncomputable section
namespace PolynomialLimitCoefficient
open Polynomial Filter
open scoped Topology

theorem constant_coefficient (P R : ℂ[X]) (F : ℂ → ℂ) (L : ℂ)
    (hF : Tendsto F (𝓝[≠] 0) (𝓝 L))
    (he : ∀ᶠ u in 𝓝[≠] (0 : ℂ), F u * R.eval u = P.eval u) :
    P.coeff 0 = L * R.coeff 0 := by
  have hR : Tendsto (fun u => R.eval u) (𝓝[≠] (0 : ℂ)) (𝓝 (R.eval 0)) :=
    (R.continuous.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds
  have hP : Tendsto (fun u => P.eval u) (𝓝[≠] (0 : ℂ)) (𝓝 (P.eval 0)) :=
    (P.continuous.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds
  have ht := (hF.mul hR).congr' he
  simpa only [coeff_zero_eq_eval_zero] using tendsto_nhds_unique hP ht

theorem coefficient_at_order (P R : ℂ[X]) (F : ℂ → ℂ) (L : ℂ)
    (hF : Tendsto F (𝓝[≠] 0) (𝓝 L))
    (he : ∀ᶠ u in 𝓝[≠] (0 : ℂ), F u * R.eval u = P.eval u)
    (r : ℕ) (hr : ∀ i < r, R.coeff i = 0) :
    P.coeff r = L * R.coeff r := by
  induction r generalizing P R with
  | zero => exact constant_coefficient P R F L hF he
  | succ r ih =>
    have hR0 : R.coeff 0 = 0 := hr 0 (by omega)
    have hP0 : P.coeff 0 = 0 := by rw [constant_coefficient P R F L hF he, hR0, mul_zero]
    have he' : ∀ᶠ u in 𝓝[≠] (0 : ℂ), F u * R.divX.eval u = P.divX.eval u := by
      filter_upwards [he, self_mem_nhdsWithin] with u hu hu0
      have hn : u ≠ 0 := by simpa using hu0
      have hp : u * P.divX.eval u = P.eval u := by
        have hh := congrArg (fun A : ℂ[X] => A.eval u) (X_mul_divX_add P)
        simpa [hP0] using hh
      have hq : u * R.divX.eval u = R.eval u := by
        have hh := congrArg (fun A : ℂ[X] => A.eval u) (X_mul_divX_add R)
        simpa [hR0] using hh
      apply mul_left_cancel₀ hn
      calc
        u * (F u * R.divX.eval u) = F u * (u * R.divX.eval u) := by ring
        _ = P.eval u := by rw [hq, hu]
        _ = u * P.divX.eval u := hp.symm
    have hz : ∀ i < r, R.divX.coeff i = 0 := by
      intro i hi
      rw [coeff_divX]
      exact hr (i+1) (by omega)
    simpa only [coeff_divX] using ih P.divX R.divX he' hz

#print axioms coefficient_at_order
end PolynomialLimitCoefficient
