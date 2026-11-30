import GluonHardness.AngularHierarchy
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Field.Lemmas

/-!
# Scalar limits for the polynomial angular hierarchy

The topology is the punctured neighborhood of zero, so cancellation never
uses a zero evaluation of the monomial. No amplitude or soft theorem is assumed.
-/

noncomputable section
namespace AngularLimit
open Polynomial Filter
open scoped Topology

variable {K : Type*} [NontriviallyNormedField K]

/-- Factor off the exact order at zero, leaving a polynomial nonzero at zero. -/
theorem factor_trailing (p : K[X]) (hp : p ≠ 0) :
    ∃ q : K[X], p = X^p.natTrailingDegree * q ∧ q.eval 0 ≠ 0 := by
  let r := p.natTrailingDegree
  have hd : (X : K[X])^r ∣ p := by
    apply X_pow_dvd_iff.mpr
    intro d hd
    exact coeff_eq_zero_of_lt_natTrailingDegree hd
  obtain ⟨q, hq⟩ := hd
  refine ⟨q, hq, ?_⟩
  have hc : p.coeff r ≠ 0 := coeff_natTrailingDegree_ne_zero.mpr hp
  have he : p.coeff r = q.coeff 0 := by
    calc
      p.coeff r = (X^r*q).coeff (0+r) := by rw [← hq]; simp
      _ = q.coeff 0 := coeff_X_pow_mul q r 0
  rw [coeff_zero_eq_eval_zero] at he
  rwa [← he]

/-- A numerator power strictly above the denominator's order gives zero limit. -/
theorem power_div_eval_tendsto_zero (p : K[X]) (hp : p ≠ 0) (k : ℕ)
    (hk : p.natTrailingDegree < k) :
    Tendsto (fun u : K => u^k / p.eval u) (𝓝[≠] 0) (𝓝 0) := by
  obtain ⟨q, hq, hq0⟩ := factor_trailing p hp
  let r := p.natTrailingDegree
  have hpos : 0 < k-r := Nat.sub_pos_of_lt hk
  have hn : Tendsto (fun u : K => u^(k-r)) (𝓝[≠] 0) (𝓝 0) := by
    have hh : Tendsto (fun u : K => u^(k-r)) (𝓝[≠] 0) (𝓝 ((0 : K)^(k-r))) :=
      ((continuous_pow (k-r)).tendsto (0 : K)).mono_left nhdsWithin_le_nhds
    simpa only [zero_pow (ne_of_gt hpos)] using hh
  have hd : Tendsto (fun u : K => q.eval u) (𝓝[≠] 0) (𝓝 (q.eval 0)) :=
    (q.continuous.tendsto 0).mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun u : K => u^(k-r) / q.eval u) (𝓝[≠] 0) (𝓝 0) := by
    simpa only [zero_div, Pi.div_def] using hn.div hd hq0
  have he : (fun u : K => u^k / p.eval u) =ᶠ[𝓝[≠] 0]
      (fun u : K => u^(k-r) / q.eval u) := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu0 : u ≠ 0 := by simpa using hu
    have hr : k = r + (k-r) := by dsimp [r]; omega
    rw [hq, eval_mul, eval_pow, eval_X]
    change u^k / (u^r * q.eval u) = _
    conv_lhs => rw [hr, pow_add]
    exact mul_div_mul_left _ _ (pow_ne_zero r hu0)
  exact (tendsto_congr' he).mpr hlim

/-- A selected monomial denominator gives limit one on the punctured neighborhood. -/
theorem selected_power_ratio_tendsto_one (k : ℕ) :
    Tendsto (fun u : K => u^k / (X^k : K[X]).eval u) (𝓝[≠] 0) (𝓝 1) := by
  have he : (fun u : K => u^k / (X^k : K[X]).eval u) =ᶠ[𝓝[≠] 0]
      (fun _ => (1 : K)) := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu0 : u ≠ 0 := by simpa using hu
    simp [pow_ne_zero k hu0]
  exact (tendsto_congr' he).mpr tendsto_const_nhds

section Recursive
open AngularHierarchy
variable {H : Type*}

/-- Actual unselected-parent scalar limit for the arbitrary-size recursive family. -/
theorem recursive_unselected_ratio_tendsto_zero (hard : H → K)
    (parent : ∀ k : ℕ, H ⊕ Fin k) (hh : Function.Injective hard)
    (k : ℕ) (i : H ⊕ Fin k) (hi : parent k ≠ i) :
    Tendsto (fun u : K => u^(k+1) /
      ((softCoordinate hard parent k).eval u - (earlierCoordinate hard parent i).eval u))
      (𝓝[≠] 0) (𝓝 0) := by
  simpa only [eval_sub] using power_div_eval_tendsto_zero
    (softCoordinate hard parent k - earlierCoordinate hard parent i)
    (recursive_difference_ne_zero hard parent k i) (k+1)
    (recursive_unselected_trailingDegree hard parent hh k i hi)

/-- Actual selected-parent scalar limit for the arbitrary-size recursive family. -/
theorem recursive_selected_ratio_tendsto_one (hard : H → K)
    (parent : ∀ k : ℕ, H ⊕ Fin k) (k : ℕ) :
    Tendsto (fun u : K => u^(k+1) /
      ((softCoordinate hard parent k).eval u -
        (earlierCoordinate hard parent (parent k)).eval u))
      (𝓝[≠] 0) (𝓝 1) := by
  have he (u : K) : (softCoordinate hard parent k).eval u -
      (earlierCoordinate hard parent (parent k)).eval u = (X^(k+1) : K[X]).eval u := by
    rw [← eval_sub, recursive_selected_difference]
  simp_rw [he]
  exact selected_power_ratio_tendsto_one (k+1)

/-- The complete Kronecker-delta limit, with all hard and earlier soft emitters. -/
theorem recursive_ratio_tendsto_delta (hard : H → K)
    (parent : ∀ k : ℕ, H ⊕ Fin k) (hh : Function.Injective hard)
    (k : ℕ) (i : H ⊕ Fin k) [Decidable (i = parent k)] :
    Tendsto (fun u : K => u^(k+1) /
      ((softCoordinate hard parent k).eval u - (earlierCoordinate hard parent i).eval u))
      (𝓝[≠] 0) (𝓝 (if i = parent k then (1 : K) else 0)) := by
  by_cases hi : i = parent k
  · subst i
    simpa using recursive_selected_ratio_tendsto_one hard parent k
  · simpa only [if_neg hi] using
      recursive_unselected_ratio_tendsto_zero hard parent hh k i (Ne.symm hi)

end Recursive

end AngularLimit

#print axioms AngularLimit.factor_trailing
#print axioms AngularLimit.power_div_eval_tendsto_zero
#print axioms AngularLimit.selected_power_ratio_tendsto_one

#print axioms AngularLimit.recursive_unselected_ratio_tendsto_zero
#print axioms AngularLimit.recursive_selected_ratio_tendsto_one
#print axioms AngularLimit.recursive_ratio_tendsto_delta
