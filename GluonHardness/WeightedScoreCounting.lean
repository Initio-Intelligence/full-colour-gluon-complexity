import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic
import Mathlib.LinearAlgebra.Lagrange

/-! Exact counting information in an integer-score partition function.

Shifting all scores by a known lower bound gives an ordinary polynomial.
Its coefficients count configurations, rather than merely detecting whether a
score threshold is attainable. Runtime and source-gadget multiplicities are
separate obligations; neither is assumed or claimed in this module. -/
noncomputable section
namespace WeightedScoreCounting
open scoped BigOperators

def polynomial {α : Type*} [Fintype α] (score : α → Int) (shift : Nat) :
    Polynomial Rat := ∑ a : α, Polynomial.X ^ (score a + shift).toNat

def count {α : Type*} [Fintype α] (score : α → Int) (k : Int) : Nat :=
  (Finset.univ.filter fun a => score a = k).card

theorem coeff_eq_count {α : Type*} [Fintype α] (score : α → Int)
    (shift : Nat) (hlo : ∀ a, -(shift : Int) ≤ score a) (n : Nat) :
    (polynomial score shift).coeff n = (count score ((n : Int) - shift) : Rat) := by
  classical
  have he (a : α) : (score a + shift).toNat = n ↔ score a = (n : Int) - shift := by
    have := hlo a
    omega
  simp only [polynomial, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow]
  simp only [eq_comm (a := n), he]
  simp only [count, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero]

theorem eval_eq_partition {α : Type*} [Fintype α] (score : α → Int)
    (shift : Nat) (hlo : ∀ a, -(shift : Int) ≤ score a)
    (x : Rat) (hx : x ≠ 0) :
    (polynomial score shift).eval x = x ^ shift * ∑ a : α, x ^ score a := by
  classical
  simp only [polynomial, Polynomial.eval_finsetSum, Polynomial.eval_pow,
    Polynomial.eval_X, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  have hn : 0 ≤ score a + (shift : Int) := by have := hlo a; omega
  rw [← zpow_natCast, Int.toNat_of_nonneg hn, zpow_add₀ hx, zpow_natCast, mul_comm]

theorem natDegree_le {α : Type*} [Fintype α] (score : α → Int)
    (shift bound : Nat) (hhi : ∀ a, score a + (shift : Int) ≤ bound) :
    (polynomial score shift).natDegree ≤ bound := by
  classical
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro a _
  simpa using (show (score a + (shift : Int)).toNat ≤ bound by
    have := hhi a
    omega)

/-- Exactly `bound+1` positive rational evaluations recover every score count.
The finite configuration space is used only in the specification polynomial. -/
theorem exact_interpolation {α : Type*} [Fintype α] (score : α → Int)
    (shift bound : Nat) (hlo : ∀ a, -(shift : Int) ≤ score a)
    (hhi : ∀ a, score a + (shift : Int) ≤ bound) :
    polynomial score shift =
      Lagrange.interpolate Finset.univ (fun i : Fin (bound+1) => (i.val+2 : Rat))
        (fun i => (i.val+2 : Rat)^shift * ∑ a : α, (i.val+2 : Rat)^score a) := by
  apply Lagrange.eq_interpolate_of_eval_eq
  · intro i _ j _ h
    apply Fin.ext
    exact_mod_cast (add_right_cancel h)
  · apply lt_of_le_of_lt Polynomial.degree_le_natDegree
    have h := natDegree_le score shift bound hhi
    simp only [Finset.card_univ, Fintype.card_fin]
    exact_mod_cast (show (polynomial score shift).natDegree < bound+1 by omega)
  · intro i _
    exact eval_eq_partition score shift hlo _ (by positivity)

#print axioms coeff_eq_count
#print axioms eval_eq_partition
#print axioms natDegree_le
#print axioms exact_interpolation
end WeightedScoreCounting
