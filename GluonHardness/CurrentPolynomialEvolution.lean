import GluonHardness.CurrentDenominator
import GluonHardness.MetricCurrentEvolution

/-! Polynomial numerators and a common denominator for the actual chiral hierarchy. -/
noncomputable section
namespace Color.CurrentPolynomialEvolution
open Polynomial CurrentDenominator AngularCurrentLimit MetricCurrentEvolution
open DepolarizationMixing DipoleWordBounds AngularHierarchy
open scoped BigOperators

def difference {h : ℕ} (hard : Fin h → ℂ) (parent : ∀ k : ℕ, Fin h ⊕ Fin k)
    (k : ℕ) (i : Fin (h+k)) : ℂ[X] :=
  softCoordinate hard parent k - earlierCoordinate hard parent (finSumFinEquiv.symm i)

def commonDenominator {h : ℕ} (hardZ hardW : Fin h → ℂ)
    (parentZ parentW : ∀ k : ℕ, Fin h ⊕ Fin k) : ℕ → ℂ[X]
  | 0 => 1
  | n+1 => denominator (difference hardZ parentZ n) (difference hardW parentW n) *
      commonDenominator hardZ hardW parentZ parentW n

def numerator {h : ℕ} (hardZ hardW : Fin h → ℂ)
    (parentZ parentW : ∀ k : ℕ, Fin h ⊕ Fin k) (ρ : StateMatrix h) :
    (n : ℕ) → PolynomialState (h+n)
  | 0 => fun x y => C (ρ x y)
  | n+1 => fun x y => C (1/2 : ℂ) * polynomialNumerator
      (difference hardZ parentZ n) (difference hardW parentW n)
      (numerator hardZ hardW parentZ parentW ρ n) x y

def degreeBudget (h : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => 2*(h+n)*(n+1)+degreeBudget h n

theorem difference_degree {h : ℕ} (hard : Fin h → ℂ)
    (parent : ∀ k : ℕ, Fin h ⊕ Fin k) (k : ℕ) (i : Fin (h+k)) :
    (difference hard parent k i).natDegree = k+1 :=
  recursive_difference_natDegree hard parent k (finSumFinEquiv.symm i)

theorem commonDenominator_degree {h : ℕ} (hardZ hardW : Fin h → ℂ)
    (parentZ parentW : ∀ k : ℕ, Fin h ⊕ Fin k) (n : ℕ) :
    (commonDenominator hardZ hardW parentZ parentW n).natDegree ≤ degreeBudget h n := by
  induction n with
  | zero => simp [commonDenominator, degreeBudget]
  | succ n ih =>
    exact natDegree_mul_le_of_le
      (denominator_degree_bound _ _ (n+1)
        (fun i => (difference_degree hardZ parentZ n i).le)
        (fun i => (difference_degree hardW parentW n i).le)) ih

theorem numerator_degree {h : ℕ} (hardZ hardW : Fin h → ℂ)
    (parentZ parentW : ∀ k : ℕ, Fin h ⊕ Fin k) (ρ : StateMatrix h) (n : ℕ)
    (x y : StateConfiguration (h+n)) :
    (numerator hardZ hardW parentZ parentW ρ n x y).natDegree ≤ degreeBudget h n := by
  induction n with
  | zero => simp [numerator, degreeBudget]
  | succ n ih =>
    have hb := polynomialNumerator_degree
      (difference hardZ parentZ n) (difference hardW parentW n)
      (numerator hardZ hardW parentZ parentW ρ n) (n+1) (degreeBudget h n)
      (fun i => (difference_degree hardZ parentZ n i).le)
      (fun i => (difference_degree hardW parentW n i).le) ih x y
    exact (natDegree_C_mul_le _ _).trans hb

theorem degreeBudget_polynomial (h n : ℕ) : degreeBudget h n ≤ 2*(h+n)*n*(n+1) := by
  induction n with
  | zero => simp [degreeBudget]
  | succ n ih =>
    rw [degreeBudget]
    nlinarith

theorem retainedCross_density_scale {r : ℕ} (A B : Fin r → ℂ) (c : ℂ)
    (ρ : StateMatrix r) : retainedCross A B (c • ρ) = c • retainedCross A B ρ := by
  simpa using retainedCross_scale 1 1 c A B ρ

theorem numerator_eval {h : ℕ} (hardZ hardW : Fin h → ℂ)
    (parentZ parentW : ∀ k : ℕ, Fin h ⊕ Fin k) (ρ : StateMatrix h) (n : ℕ) (u : ℂ)
    (hl : Legal hardZ hardW parentZ parentW n u) :
    evalState (numerator hardZ hardW parentZ parentW ρ n) u =
      (commonDenominator hardZ hardW parentZ parentW n).eval u •
      rawEvolution hardZ hardW parentZ parentW ρ n u := by
  induction n with
  | zero => ext x y; simp [numerator, evalState, commonDenominator, rawEvolution]
  | succ n ih =>
    have hlprev : Legal hardZ hardW parentZ parentW n u :=
      fun k i => hl ⟨k.val, by omega⟩ i
    have hz : ∀ i, (difference hardZ parentZ n i).eval u ≠ 0 := by
      intro i
      simpa only [difference, eval_sub, emitted, earlier] using (hl ⟨n, by omega⟩ i).1
    have hw : ∀ i, (difference hardW parentW n i).eval u ≠ 0 := by
      intro i
      simpa only [difference, eval_sub, emitted, earlier] using (hl ⟨n, by omega⟩ i).2
    have hs : evalState (numerator hardZ hardW parentZ parentW ρ (n+1)) u =
        (1/2 : ℂ) • evalState (polynomialNumerator
          (difference hardZ parentZ n) (difference hardW parentW n)
          (numerator hardZ hardW parentZ parentW ρ n)) u := by
      ext x y
      simp [evalState, numerator]
    rw [hs, polynomialNumerator_eval _ _ _ u hz hw, ih hlprev, retainedCross_density_scale]
    have hzweight : (fun i => ((difference hardZ parentZ n i).eval u)⁻¹) =
        rawWeight hardZ parentZ n u := by
      funext i
      simp [difference, rawWeight]
    have hwweight : (fun i => ((difference hardW parentW n i).eval u)⁻¹) =
        rawWeight hardW parentW n u := by
      funext i
      simp [difference, rawWeight]
    rw [hzweight, hwweight]
    simp only [commonDenominator, eval_mul, rawEvolution, smul_smul]
    congr 1
    ring

theorem commonDenominator_ne_zero {h : ℕ} (hardZ hardW : Fin h → ℂ)
    (parentZ parentW : ∀ k : ℕ, Fin h ⊕ Fin k) (n : ℕ) :
    commonDenominator hardZ hardW parentZ parentW n ≠ 0 := by
  induction n with
  | zero => exact one_ne_zero
  | succ n ih =>
    apply mul_ne_zero _ ih
    apply mul_ne_zero
    · exact Finset.prod_ne_zero_iff.mpr (fun i _ =>
        recursive_difference_ne_zero hardZ parentZ n (finSumFinEquiv.symm i))
    · exact Finset.prod_ne_zero_iff.mpr (fun i _ =>
        recursive_difference_ne_zero hardW parentW n (finSumFinEquiv.symm i))

def traceNumerator {h : ℕ} (hardZ hardW : Fin h → ℂ)
    (parentZ parentW : ∀ k : ℕ, Fin h ⊕ Fin k) (ρ : StateMatrix h) (n : ℕ) : ℂ[X] :=
  ∑ x, numerator hardZ hardW parentZ parentW ρ n x x

theorem traceNumerator_degree {h : ℕ} (hardZ hardW : Fin h → ℂ)
    (parentZ parentW : ∀ k : ℕ, Fin h ⊕ Fin k) (ρ : StateMatrix h) (n : ℕ) :
    (traceNumerator hardZ hardW parentZ parentW ρ n).natDegree ≤ 2*(h+n)*n*(n+1) := by
  exact (natDegree_sum_le_of_forall_le _ _ (fun x _ =>
    numerator_degree hardZ hardW parentZ parentW ρ n x x)).trans (degreeBudget_polynomial h n)

theorem traceNumerator_metric_eval {h : ℕ} (hardZ hardW : Fin h → ℂ)
    (parentZ parentW : ∀ k : ℕ, Fin h ⊕ Fin k) (ρ : StateMatrix h) (n : ℕ) (u : ℂ)
    (hρ : ∀ b, ColorConservation.totalCharge h b*ρ = 0 ∧ ρ*ColorConservation.totalCharge h b = 0)
    (hl : Legal hardZ hardW parentZ parentW n u) :
    (traceNumerator hardZ hardW parentZ parentW ρ n).eval u =
      (commonDenominator hardZ hardW parentZ parentW n).eval u *
      Matrix.trace (metricEvolution hardZ hardW parentZ parentW ρ n u) := by
  have ht := congrArg Matrix.trace (numerator_eval hardZ hardW parentZ parentW ρ n u hl)
  rw [Matrix.trace_smul, ← metricEvolution_eq_raw hardZ hardW parentZ parentW ρ hρ n u hl] at ht
  simpa only [traceNumerator, eval_finsetSum, Matrix.trace, Matrix.diag_apply, evalState, smul_eq_mul] using ht

#print axioms commonDenominator_degree
#print axioms numerator_degree
#print axioms degreeBudget_polynomial
#print axioms numerator_eval
#print axioms commonDenominator_ne_zero
#print axioms traceNumerator_degree
#print axioms traceNumerator_metric_eval
end Color.CurrentPolynomialEvolution
