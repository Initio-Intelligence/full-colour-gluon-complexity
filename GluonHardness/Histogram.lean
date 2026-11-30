import Mathlib.Data.Nat.Factorization.Basic

/-!
# Separating products for the fixed SU(3) gadget spectrum

This proves the collision claim in Section 5 of
the fixed-SU(3) counting construction of the accompanying paper. The five counts are arbitrary natural
numbers. Prime valuations are derived from the actual integer products;
they are not hypotheses. This file does not prove a counting reduction.
-/

namespace Color

/-- Counts in the order `(P1, P20, P27, P8s, P8a)`. -/
@[ext] structure Histogram where
  h1 : ℕ
  h20 : ℕ
  h27 : ℕ
  hs : ℕ
  ha : ℕ
  deriving DecidableEq

namespace Histogram

def total (h : Histogram) : ℕ := h.h1 + h.h20 + h.h27 + h.hs + h.ha

/-- The actual product of the five integer eigenvalues. -/
def product (h : Histogram) : ℕ :=
  432 ^ h.h1 * 144 ^ h.h20 * 176 ^ h.h27 * 216 ^ h.hs * 504 ^ h.ha

theorem product_pos (h : Histogram) : 0 < h.product := by
  unfold product
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
    (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
    (Nat.pow_pos (by decide))) (Nat.pow_pos (by decide)))
    (Nat.pow_pos (by decide))

theorem product_ne_zero (h : Histogram) : h.product ≠ 0 :=
  Nat.ne_of_gt (product_pos h)

/-- Factorization turns the actual product into the sum of its valuations. -/
theorem factorization_product (h : Histogram) (p : ℕ) :
    h.product.factorization p =
      h.h1 * (432 : ℕ).factorization p +
      h.h20 * (144 : ℕ).factorization p +
      h.h27 * (176 : ℕ).factorization p +
      h.hs * (216 : ℕ).factorization p +
      h.ha * (504 : ℕ).factorization p := by
  simp [product, Nat.factorization_mul]

-- First certify the integer factorizations using prime powers. Closed
-- arithmetic and primality facts use ordinary kernel-checked `decide`.
private theorem factorization_432 : (432 : ℕ).factorization =
    Finsupp.single 2 4 + Finsupp.single 3 3 := by
  rw [show (432 : ℕ) = 2 ^ 4 * 3 ^ 3 by decide]
  rw [Nat.factorization_mul (by decide) (by decide),
    (by decide : Nat.Prime 2).factorization_pow,
    (by decide : Nat.Prime 3).factorization_pow]

private theorem factorization_144 : (144 : ℕ).factorization =
    Finsupp.single 2 4 + Finsupp.single 3 2 := by
  rw [show (144 : ℕ) = 2 ^ 4 * 3 ^ 2 by decide]
  rw [Nat.factorization_mul (by decide) (by decide),
    (by decide : Nat.Prime 2).factorization_pow,
    (by decide : Nat.Prime 3).factorization_pow]

private theorem factorization_176 : (176 : ℕ).factorization =
    Finsupp.single 2 4 + Finsupp.single 11 1 := by
  rw [show (176 : ℕ) = 2 ^ 4 * 11 by decide]
  rw [Nat.factorization_mul (by decide) (by decide),
    (by decide : Nat.Prime 2).factorization_pow,
    (by decide : Nat.Prime 11).factorization]

private theorem factorization_216 : (216 : ℕ).factorization =
    Finsupp.single 2 3 + Finsupp.single 3 3 := by
  rw [show (216 : ℕ) = 2 ^ 3 * 3 ^ 3 by decide]
  rw [Nat.factorization_mul (by decide) (by decide),
    (by decide : Nat.Prime 2).factorization_pow,
    (by decide : Nat.Prime 3).factorization_pow]

private theorem factorization_504 : (504 : ℕ).factorization =
    Finsupp.single 2 3 + Finsupp.single 3 2 + Finsupp.single 7 1 := by
  rw [show (504 : ℕ) = 2 ^ 3 * 3 ^ 2 * 7 by decide]
  rw [Nat.factorization_mul (by decide) (by decide),
    Nat.factorization_mul (by decide) (by decide),
    (by decide : Nat.Prime 2).factorization_pow,
    (by decide : Nat.Prime 3).factorization_pow,
    (by decide : Nat.Prime 7).factorization]

private theorem factors_two :
    (432 : ℕ).factorization 2 = 4 ∧ (144 : ℕ).factorization 2 = 4 ∧
    (176 : ℕ).factorization 2 = 4 ∧ (216 : ℕ).factorization 2 = 3 ∧
    (504 : ℕ).factorization 2 = 3 := by
  simp [factorization_432, factorization_144, factorization_176,
    factorization_216, factorization_504]

private theorem factors_three :
    (432 : ℕ).factorization 3 = 3 ∧ (144 : ℕ).factorization 3 = 2 ∧
    (176 : ℕ).factorization 3 = 0 ∧ (216 : ℕ).factorization 3 = 3 ∧
    (504 : ℕ).factorization 3 = 2 := by
  simp [factorization_432, factorization_144, factorization_176,
    factorization_216, factorization_504]

private theorem factors_seven :
    (432 : ℕ).factorization 7 = 0 ∧ (144 : ℕ).factorization 7 = 0 ∧
    (176 : ℕ).factorization 7 = 0 ∧ (216 : ℕ).factorization 7 = 0 ∧
    (504 : ℕ).factorization 7 = 1 := by
  simp [factorization_432, factorization_144, factorization_176,
    factorization_216, factorization_504]

private theorem factors_eleven :
    (432 : ℕ).factorization 11 = 0 ∧ (144 : ℕ).factorization 11 = 0 ∧
    (176 : ℕ).factorization 11 = 1 ∧ (216 : ℕ).factorization 11 = 0 ∧
    (504 : ℕ).factorization 11 = 0 := by
  simp [factorization_432, factorization_144, factorization_176,
    factorization_216, factorization_504]

theorem valuation_two (h : Histogram) :
    h.product.factorization 2 = 4 * h.h1 + 4 * h.h20 + 4 * h.h27 +
      3 * h.hs + 3 * h.ha := by
  rcases factors_two with ⟨a, b, c, d, e⟩
  simp [factorization_product, a, b, c, d, e, Nat.mul_comm]

theorem valuation_three (h : Histogram) :
    h.product.factorization 3 = 3 * h.h1 + 2 * h.h20 + 3 * h.hs +
      2 * h.ha := by
  rcases factors_three with ⟨a, b, c, d, e⟩
  simp [factorization_product, a, b, c, d, e, Nat.mul_comm]

theorem valuation_seven (h : Histogram) : h.product.factorization 7 = h.ha := by
  rcases factors_seven with ⟨a, b, c, d, e⟩
  simp [factorization_product, a, b, c, d, e]

theorem valuation_eleven (h : Histogram) : h.product.factorization 11 = h.h27 := by
  rcases factors_eleven with ⟨a, b, c, d, e⟩
  simp [factorization_product, a, b, c, d, e]

/-- Actual eigenvalue products separate all histograms of the same total. -/
theorem eq_of_total_eq_of_product_eq {h g : Histogram}
    (ht : h.total = g.total) (hp : h.product = g.product) : h = g := by
  have h2 := congrArg (fun n : ℕ => n.factorization 2) hp
  have h3 := congrArg (fun n : ℕ => n.factorization 3) hp
  have h7 := congrArg (fun n : ℕ => n.factorization 7) hp
  have h11 := congrArg (fun n : ℕ => n.factorization 11) hp
  simp only [valuation_two] at h2
  simp only [valuation_three] at h3
  simp only [valuation_seven] at h7
  simp only [valuation_eleven] at h11
  unfold total at ht
  ext <;> omega

/-- The fixed-total product map is injective for every natural total, including zero. -/
theorem product_injective (m : ℕ) :
    Function.Injective (fun h : {h : Histogram // h.total = m} => h.val.product) := by
  intro h g hp
  apply Subtype.ext
  exact eq_of_total_eq_of_product_eq (h.property.trans g.property.symm) hp

/-- Distinct histograms of a common total have distinct, nonzero bases. -/
theorem product_ne_of_ne {h g : Histogram} (ht : h.total = g.total) (hne : h ≠ g) :
    h.product ≠ g.product := by
  intro hp
  exact hne (eq_of_total_eq_of_product_eq ht hp)

#print axioms factorization_product
#print axioms valuation_two
#print axioms valuation_three
#print axioms valuation_seven
#print axioms valuation_eleven
#print axioms product_pos
#print axioms product_ne_zero
#print axioms product_injective

end Histogram
end Color
