import GluonHardness.GadgetSelection
import GluonHardness.VandermondeBounds
import GluonHardness.ResourceBounds

namespace Color.GadgetSelection

/-- Actual histogram products as natural numbers, before field interpretation. -/
noncomputable def naturalBases (m : ℕ) (j : Fin (queryCount m)) : ℕ :=
  (histogramEnumeration m j).val.product

/-- Explicit precision amplification for the concrete reconstruction functional. -/
theorem recoverHardTensor_error (m : ℕ) (y z : Fin (queryCount m) → ℝ)
    (δ : ℝ) (hδ : 0 ≤ δ) (he : ∀ i, |y i - z i| ≤ δ) :
    |recoverHardTensor m y - recoverHardTensor m z| ≤
      (queryCount m : ℝ)^2 * ((queryCount m).factorial : ℝ) *
        ((2 : ℝ)^(9*m))^(queryCount m * queryCount m) * δ := by
  classical
  let n := queryCount m
  let C : ℝ := (n : ℝ) * (n.factorial : ℝ) * ((2 : ℝ)^(9*m))^(n*n) * δ
  have hf : Function.Injective (naturalBases m) := by
    intro i j h
    apply histogramBases_injective m
    change (naturalBases m i : ℝ) = (naturalBases m j : ℝ)
    exact_mod_cast h
  have hp : ∀ i, 0 < naturalBases m i :=
    fun i => Histogram.product_pos (histogramEnumeration m i).val
  have hb : ∀ i, (naturalBases m i : ℝ) ≤ (2 : ℝ)^(9*m) := by
    intro i
    have h := histogram_product_binary_bound (histogramEnumeration m i).val
    rw [(histogramEnumeration m i).property] at h
    exact_mod_cast h
  have hc : ∀ j, |recoverPositiveMoments (histogramBases m) y j -
      recoverPositiveMoments (histogramBases m) z j| ≤ C := by
    intro j
    exact natural_moment_recovery_error (naturalBases m) hf hp _
      (one_le_pow₀ (by norm_num)) hb y z δ hδ he j
  have cpos : 0 ≤ C := by dsimp [C]; positivity
  unfold recoverHardTensor
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ h ∈ Finset.univ with h.val.h1 = 0,
        |recoverPositiveMoments (histogramBases m) y ((histogramEnumeration m).symm h) -
         recoverPositiveMoments (histogramBases m) z ((histogramEnumeration m).symm h)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _h ∈ Finset.univ with _h.val.h1 = 0, C :=
      Finset.sum_le_sum (fun h _ => hc _)
    _ ≤ ∑ _h : Histogram.FixedTotal m, C :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => cpos)
    _ = _ := by simp [C, n, queryCount]; ring

#print axioms recoverHardTensor_error

/-- A fully explicit polynomial guard-bit allowance for histogram reconstruction. -/
def guardBits (m : ℕ) : ℕ := 2 * (m+1)^4 + (9*m+1) * ((m+1)^4)^2

theorem amplification_binary_bound (m n : ℕ) (hn : n ≤ (m+1)^4) :
    n^2 * n.factorial * (2^(9*m))^(n*n) ≤ 2^(guardBits m) := by
  have hf : n.factorial ≤ 2^(n*n) := by
    calc
      n.factorial ≤ n^n := Nat.factorial_le_pow n
      _ ≤ (2^n)^n := Nat.pow_le_pow_left (Nat.le_of_lt (Nat.lt_two_pow_self (n := n))) n
      _ = _ := (pow_mul _ _ _).symm
  have hs : n^2 ≤ 2^(2*n) := by
    calc
      n^2 ≤ (2^n)^2 := Nat.pow_le_pow_left (Nat.le_of_lt (Nat.lt_two_pow_self (n := n))) 2
      _ = _ := by rw [← pow_mul, Nat.mul_comm n 2]
  calc
    _ ≤ 2^(2*n) * 2^(n*n) * (2^(9*m))^(n*n) := by gcongr
    _ = 2^(2*n + (9*m+1)*n^2) := by
      rw [← pow_mul, ← pow_add, ← pow_add]
      congr 1
      ring
    _ ≤ 2^(guardBits m) := by
      apply Nat.pow_le_pow_right (by decide)
      unfold guardBits
      gcongr

/-- Uniform sample error is amplified by at most 2 raised to an explicit
polynomial in the original number of network sites. -/
theorem recoverHardTensor_error_binary (m : ℕ) (y z : Fin (queryCount m) → ℝ)
    (δ : ℝ) (hδ : 0 ≤ δ) (he : ∀ i, |y i - z i| ≤ δ) :
    |recoverHardTensor m y - recoverHardTensor m z| ≤ (2 : ℝ)^(guardBits m) * δ := by
  have ha : (queryCount m : ℝ)^2 * ((queryCount m).factorial : ℝ) *
      ((2 : ℝ)^(9*m))^(queryCount m * queryCount m) ≤ (2 : ℝ)^(guardBits m) := by
    exact_mod_cast amplification_binary_bound m (queryCount m) (queryCount_le m)
  exact (recoverHardTensor_error m y z δ hδ he).trans (mul_le_mul_of_nonneg_right ha hδ)

#print axioms amplification_binary_bound
#print axioms recoverHardTensor_error_binary
end Color.GadgetSelection
