import GluonHardness.WeightedScoreCounting
import Mathlib.Algebra.Polynomial.BigOperators

/-! Leading-coefficient extraction for a finite network whose port factors
have the form z*P+Q. This algebraic lemma does not supply the graph/network
fiber identity: that must be proved for the literal compiled gadgets. -/
noncomputable section
namespace CountingMixerPolynomial
open scoped BigOperators
open Polynomial
variable {A I : Type*} [Fintype A] [Fintype I]

def polynomial (w : A → Rat) (p q : A → I → Rat) : Polynomial Rat :=
  ∑a, C (w a) * ∏i, (C (p a i)*X + C (q a i))

theorem linear_degree (p q : Rat) : (C p*X+C q).natDegree ≤ 1 := by
  apply natDegree_add_le_of_degree_le
  · exact (natDegree_mul_le).trans (by simp)
  · simp

theorem degree_bound (w : A → Rat) (p q : A → I → Rat) :
    (polynomial w p q).natDegree ≤ Fintype.card I := by
  classical
  apply natDegree_sum_le_of_forall_le
  intro a _
  apply (natDegree_mul_le).trans
  simp only [natDegree_C, zero_add]
  apply (natDegree_prod_le _ _).trans
  calc
    ∑i, (C (p a i)*X+C (q a i)).natDegree ≤ ∑_i : I, 1 :=
      Finset.sum_le_sum (f := fun i => (C (p a i)*X+C (q a i)).natDegree)
        (fun i _ => linear_degree _ _)
    _ = Fintype.card I := by simp

theorem top_coefficient (w : A → Rat) (p q : A → I → Rat) :
    (polynomial w p q).coeff (Fintype.card I) = ∑a, w a * ∏i, p a i := by
  classical
  simp only [polynomial, finsetSum_coeff, coeff_C_mul]
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  have h := coeff_prod_of_natDegree_le (s := Finset.univ)
    (fun i => C (p a i)*X+C (q a i)) 1 (fun i _ => linear_degree _ _)
  simpa using h

theorem eval_eq (w : A → Rat) (p q : A → I → Rat) (z : Rat) :
    (polynomial w p q).eval z = ∑a, w a * ∏i, (z*p a i+q a i) := by
  classical
  simp only [polynomial, eval_finsetSum, eval_mul, eval_C, eval_prod, eval_add, eval_X, mul_comm]

/-- The r=i+1 samples avoid the zero-step exception in the mixer power law. -/
def node (i : Nat) : Rat := 3969^(i+1)

theorem node_injective : Function.Injective node := by
  intro i j h
  have h' := (pow_right_strictMono₀ (by norm_num : (1 : Rat)<3969)).injective h
  omega

theorem node_eq_mixer_parameter (i : Nat) : node i = (63 : Rat)^(2*(i+1)) := by
  unfold node
  rw [pow_mul]
  norm_num

theorem exact_interpolation (w : A → Rat) (p q : A → I → Rat) :
    polynomial w p q = Lagrange.interpolate Finset.univ
      (fun i : Fin (Fintype.card I+1) => node i.val)
      (fun i => ∑a, w a * ∏j, (node i.val*p a j+q a j)) := by
  apply Lagrange.eq_interpolate_of_eval_eq
  · intro i _ j _ h
    exact Fin.ext (node_injective h)
  · apply lt_of_le_of_lt Polynomial.degree_le_natDegree
    have h := degree_bound w p q
    simp only [Finset.card_univ, Fintype.card_fin]
    exact_mod_cast (show (polynomial w p q).natDegree < Fintype.card I+1 by omega)
  · intro i _
    exact eval_eq w p q (node i.val)

#print axioms top_coefficient
#print axioms exact_interpolation
end CountingMixerPolynomial
