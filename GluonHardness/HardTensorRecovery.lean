import Mathlib.Algebra.BigOperators.Field
import GluonHardness.GadgetPrecision

namespace Color.GadgetSelection

/-- Integral local tensor whose division by eight is the actual I-U/8. -/
def hardInteger : TensorNetwork.LocalTensor ℤ := fun a =>
  (if a 0 = a 2 ∧ a 1 = a 3 then 8 else 0) -
    (if a 0 = a 1 ∧ a 2 = a 3 then 1 else 0)

theorem hardInteger_entry (a : Fin 4 → Fin 8) :
    TensorNetwork.ofCurried hardTensor a = (hardInteger a : ℝ) / 8 := by
  rw [TensorNetwork.ofCurried, hardTensor_apply]
  unfold hardInteger
  split_ifs <;> norm_num

/-- Actual selected network contractions belong to the lattice 8^(-m) Z. -/
theorem hardTensor_lattice {m e : ℕ} (N : TensorNetwork m e) :
    N.evaluate (TensorNetwork.ofCurried hardTensor) =
      ((N.evaluate hardInteger : ℤ) : ℝ) / (8 : ℝ)^m := by
  unfold TensorNetwork.evaluate TensorNetwork.evaluateAt
  simp_rw [hardInteger_entry]
  simp only [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← Finset.sum_div, Int.cast_sum, Int.cast_prod]

/-- Polynomial-precision actual gadget samples recover the selected network's
exact integer numerator by a specified algebraic reconstruction and floor. -/
theorem recover_hardInteger {m e : ℕ} (N : TensorNetwork m e)
    (y : Fin (queryCount m) → ℝ) (δ : ℝ) (hδ : 0 ≤ δ)
    (he : ∀ i, |y i - gadgetChainSamples N i| ≤ δ)
    (hsmall : δ < 1 / (2 : ℝ)^(guardBits m + 3*m + 1)) :
    Int.floor ((8 : ℝ)^m * recoverHardTensor m y + 1/2) = N.evaluate hardInteger := by
  have hp : (0 : ℝ) < 8^m := by positivity
  have hq : (0 : ℝ) < 2^(guardBits m) := by positivity
  have hbound := recoverHardTensor_error_binary m y (gadgetChainSamples N) δ hδ he
  rw [recoverHardTensor_correct] at hbound
  have hscale : (8 : ℝ)^m * (2 : ℝ)^(guardBits m) *
      (1 / (2 : ℝ)^(guardBits m + 3*m + 1)) = 1/2 := by
    have heq : (2 : ℝ)^(guardBits m + 3*m + 1) =
        (8 : ℝ)^m * (2 : ℝ)^(guardBits m) * 2 := by
      rw [pow_add, pow_add, pow_mul]
      norm_num
      ring
    rw [heq]
    field_simp
  have herr : |(8 : ℝ)^m * recoverHardTensor m y - ((N.evaluate hardInteger : ℤ) : ℝ)| < 1/2 := by
    have hid : (8 : ℝ)^m * recoverHardTensor m y - ((N.evaluate hardInteger : ℤ) : ℝ) =
        (8 : ℝ)^m * (recoverHardTensor m y - N.evaluate (TensorNetwork.ofCurried hardTensor)) := by
      rw [hardTensor_lattice]
      field_simp
    rw [hid, abs_mul, abs_of_pos hp]
    calc
      _ ≤ (8 : ℝ)^m * ((2 : ℝ)^(guardBits m) * δ) :=
        mul_le_mul_of_nonneg_left hbound hp.le
      _ < (8 : ℝ)^m * (2 : ℝ)^(guardBits m) *
          (1 / (2 : ℝ)^(guardBits m + 3*m + 1)) := by
        simpa only [mul_assoc] using mul_lt_mul_of_pos_left hsmall (mul_pos hp hq)
      _ = _ := hscale
  apply Int.floor_eq_iff.mpr
  rcases abs_lt.mp herr with ⟨hl, hu⟩
  constructor <;> linarith

#print axioms hardInteger_entry
#print axioms hardTensor_lattice
#print axioms recover_hardInteger
end Color.GadgetSelection
