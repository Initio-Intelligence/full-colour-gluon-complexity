import Mathlib.RingTheory.PowerSeries.Log
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic

/-! Formal logarithm of the ordinary scalar-entry determinant, over a rational
coefficient algebra. The indeterminate records total walk length. -/
noncomputable section
open scoped BigOperators PowerSeries
namespace FormalLogDet
open Matrix PowerSeries
variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [CommRing A]

private theorem derivative_product (s : Finset ι) (f : ι → PowerSeries A) :
    derivative (∏ j ∈ s, f j) =
      ∑ j ∈ s, ∏ k ∈ s, Function.update f j (derivative (f j)) k := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi,Finset.sum_insert hi,Function.update_self,
      Derivation.leibniz,smul_eq_mul,ih,Finset.mul_sum]
    have hkeep : (∏ k ∈ s, Function.update f i (derivative (f i)) k) = ∏ k ∈ s, f k := by
      apply Finset.prod_congr rfl
      intro k hk
      exact Function.update_of_ne (show k≠i by intro he; subst k; exact hi hk) _ _
    rw [hkeep]
    rw [add_comm]
    congr 1
    · ring
    · apply Finset.sum_congr rfl
      intro j hj
      rw [Function.update_of_ne (show i≠j by intro he; subst j; exact hi hj)]

theorem derivative_det (M : Matrix ι ι (PowerSeries A)) :
    derivative M.det = ∑ j, (M.updateCol j (fun i => derivative (M i j))).det := by
  classical
  have hcast (z : ℤ) : derivative (z : PowerSeries A) = 0 := by
    rw [← map_intCast (PowerSeries.C : A →+* PowerSeries A) z,derivative_C]
  simp only [det_apply',map_sum,Derivation.leibniz,smul_eq_mul]
  simp only [hcast, mul_zero,add_zero,zero_mul,zero_add, derivative_product,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro σ _
  congr 1
  apply Finset.prod_congr rfl
  intro k _
  by_cases h : k=j
  · subst k; simp
  · simp [Matrix.updateCol,Function.update_of_ne h,h]

/-- Matrix logarithmic derivative, avoiding division by the determinant. -/
theorem differential_det (M Q : Matrix ι ι (PowerSeries A))
    (h : ∀ i j, derivative (M i j)=(M*Q) i j) :
    derivative M.det = Q.trace*M.det := by
  rw [derivative_det,trace, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  have hh : (fun i => derivative (M i j)) = (fun i => ∑ k, (Q k j) • M i k) := by
    funext i
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,h,Matrix.mul_apply,Matrix.col_apply]
    apply Finset.sum_congr rfl
    intro k _; ring
  rw [hh]
  exact Matrix.det_updateCol_sum M j (fun k => Q k j)


/-- The matrix pencil with a separate central variable for the walk length. -/
def pencil (M : Matrix ι ι A) : Matrix ι ι (PowerSeries A) :=
  1 - (X : PowerSeries A) • M.map C

private def tail (M : Matrix ι ι A) : Matrix ι ι (PowerSeries A) :=
  fun i j => mk fun n => (M^(n+1)) i j

private theorem const_mul_tail (M : Matrix ι ι A) (n : ℕ) (i j : ι) :
    coeff n ((M.map C * tail M) i j) = (M^(n+2)) i j := by
  rw [show n+2= (n+1)+1 by omega,pow_succ']
  simp [Matrix.mul_apply,coeff_C_mul,tail]

private theorem pencil_times_tail (M : Matrix ι ι A) :
    pencil M * tail M = M.map C := by
  rw [pencil,sub_mul,one_mul,Matrix.smul_mul]
  ext i j n
  cases n with
  | zero => simp [tail,coeff_zero_eq_constantCoeff_apply]
  | succ n =>
    simp only [Matrix.sub_apply, Matrix.smul_apply,smul_eq_mul,map_sub,coeff_succ_X_mul,
      const_mul_tail, tail,coeff_mk, Matrix.map_apply,coeff_C, Nat.succ_ne_zero,ite_false]
    ring

theorem determinant_constant (M : Matrix ι ι A) : constantCoeff (pencil M).det = 1 := by
  rw [RingHom.map_det]
  have h : constantCoeff.mapMatrix (pencil M) = 1 := by
    ext i j
    simp [pencil, Matrix.one_apply, apply_ite constantCoeff]
  rw [h, Matrix.det_one]

theorem determinant_derivative (M : Matrix ι ι A) :
    derivative (pencil M).det = -(tail M).trace * (pencil M).det := by
  rw [← Matrix.trace_neg]
  apply differential_det
  intro i j
  rw [Matrix.mul_neg,pencil_times_tail]
  simp [pencil, Matrix.one_apply, apply_ite derivative, Derivation.leibniz,derivative_X,
    smul_eq_mul]

variable [Algebra ℚ A]

theorem derivative_log_mul {f : PowerSeries A} (hc : constantCoeff f=1) :
    derivative (logOf f) * f = derivative f := by
  have hg : HasSubst (f-1) := HasSubst.of_constantCoeff_zero' (by simp [hc])
  have h := congrArg (fun t : PowerSeries A => t.subst (f-1))
    (derivative_log_mul_one_add_X (A := A))
  change (_*_ : PowerSeries A).subst (f-1) = (1 : PowerSeries A).subst (f-1) at h
  rw [subst_mul hg] at h
  simp only [← coe_substAlgHom hg (R := A), map_add, map_one] at h
  have hx : substAlgHom hg (PowerSeries.X : PowerSeries A) = f-1 := by rw [coe_substAlgHom]; exact subst_X hg
  rw [hx] at h
  have hh : (1 : PowerSeries A)+(f-1)=f := by ring
  rw [hh] at h
  rw [logOf_eq,derivative_subst hg,map_sub,derivative_one,sub_zero]
  rw [← coe_substAlgHom hg (R := A)]
  linear_combination derivative f * h

theorem logdet_derivative (M : Matrix ι ι A) :
    derivative (logOf (pencil M).det) = -(tail M).trace := by
  have hu : IsUnit (pencil M).det := isUnit_iff_constantCoeff.mpr (by simp [determinant_constant])
  apply hu.mul_left_inj.mp
  rw [derivative_log_mul (determinant_constant M),determinant_derivative]

/-- Every positive-degree coefficient of log det(I − tM). This holds over
any commutative rational algebra, including polynomials in leg sources. -/
theorem coefficient (M : Matrix ι ι A) (n : ℕ) :
    coeff (n+1) (logOf (pencil M).det) =
      algebraMap ℚ A (-1/(n+1 : ℚ)) * (M^(n+1)).trace := by
  have h := congrArg (coeff n) (logdet_derivative M)
  change coeff n (derivative _) = coeff n (-_) at h
  simp only [coeff_derivative,map_neg,Matrix.trace,Matrix.diag_apply,map_sum,tail,coeff_mk] at h
  have hc : (n+1 : A) * algebraMap ℚ A (-1/(n+1 : ℚ)) = -1 := by
    have hn : (n+1 : ℚ)≠0 := by positivity
    have hx : (n+1 : ℚ)*(-1/(n+1 : ℚ)) = -1 := by field_simp
    simpa using congrArg (algebraMap ℚ A) hx
  unfold Matrix.trace
  simp only [Matrix.diag_apply]
  linear_combination -(algebraMap ℚ A (-1/(n+1 : ℚ))) * h +
    coeff (n+1) (logOf (pencil M).det) * hc

#print axioms coefficient


/-- The disconnected contribution at degree four when there are no one-cycles. -/
theorem degree_four {f : PowerSeries A} (hc : constantCoeff f=1)
    (h1 : coeff 1 (logOf f)=0) :
    2 * coeff 4 f = 2 * coeff 4 (logOf f) + (coeff 2 (logOf f))^2 := by
  have eqn (k : ℕ) : (∑ i ∈ Finset.range (k+1),
      (coeff (i+1) (logOf f)*(i+1:A))*coeff (k-i) f) =
        coeff (k+1) f*(k+1) := by
    have h := congrArg (coeff k) (derivative_log_mul hc)
    change coeff k (_*_) = coeff k (derivative f) at h
    rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,coeff_derivative] at h
    simpa only [coeff_derivative] using h
  have hbase : coeff 0 f=1 := by rwa [coeff_zero_eq_constantCoeff_apply]
  have e0 := eqn 0
  have e1 := eqn 1
  have e3 := eqn 3
  norm_num [Finset.sum_range_succ,h1,hbase] at e0 e1 e3
  rw [← e0] at e3
  have htwo : (2:A)*algebraMap ℚ A (1/2:ℚ)=1 := by
    rw [← map_ofNat (algebraMap ℚ A) 2, ← map_mul,show (2:ℚ)*(1/2)=1 by norm_num,map_one]
  linear_combination (norm := ring)
    -(algebraMap ℚ A (1/2:ℚ))*e3 -
    (coeff 2 (logOf f))*(algebraMap ℚ A (1/2:ℚ))*e1 +
    (2*coeff 4 (logOf f) + (coeff 2 (logOf f))^2-2*coeff 4 f)*htwo

#print axioms degree_four

end FormalLogDet
