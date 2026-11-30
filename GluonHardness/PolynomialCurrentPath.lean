import GluonHardness.RealSliceCoordinates
import GluonHardness.CurrentPolynomialEvolution

/-! Polynomial representations of the actual retained metric current along arbitrary coordinate paths. -/
noncomputable section
namespace Color.PolynomialCurrentPath
open Polynomial CurrentDenominator AngularCurrentLimit MetricCurrentEvolution ColorConservation
open BilinearCurrent DipoleWordBounds DepolarizationMixing
open scoped BigOperators

abbrev Coordinates (h : ℕ) := (Fin h ⊕ ℕ) → ℂ[X]

def earlierLabel {h k : ℕ} (i : Fin (h+k)) : Fin h ⊕ ℕ :=
  (finSumFinEquiv.symm i).map id Fin.val

def difference {h : ℕ} (Z : Coordinates h) (k : ℕ) (i : Fin (h+k)) : ℂ[X] :=
  Z (.inr k) - Z (earlierLabel i)

def Legal {h : ℕ} (Z W : Coordinates h) (n : ℕ) (u : ℂ) : Prop :=
  ∀ k : Fin n, ∀ i : Fin (h+k.val),
    (difference Z k.val i).eval u ≠ 0 ∧ (difference W k.val i).eval u ≠ 0

def metric {h : ℕ} (Z W : Coordinates h) (ρ : StateMatrix h) (u : ℂ) :
    (n : ℕ) → StateMatrix (h+n)
  | 0 => ρ
  | n+1 => retainedMetric (fun i => (Z (earlierLabel i)).eval u)
      (fun i => (W (earlierLabel i)).eval u) ((Z (.inr n)).eval u) ((W (.inr n)).eval u)
      (metric Z W ρ u n)

def raw {h : ℕ} (Z W : Coordinates h) (ρ : StateMatrix h) (u : ℂ) :
    (n : ℕ) → StateMatrix (h+n)
  | 0 => ρ
  | n+1 => (1/2 : ℂ) • retainedCross (fun i => ((difference Z n i).eval u)⁻¹)
      (fun i => ((difference W n i).eval u)⁻¹) (raw Z W ρ u n)

theorem raw_conservation {h : ℕ} (Z W : Coordinates h) (ρ : StateMatrix h) (u : ℂ)
    (hρ : ∀ b, totalCharge h b*ρ = 0 ∧ ρ*totalCharge h b = 0) (n : ℕ) (b : ColorIndex) :
    totalCharge (h+n) b*raw Z W ρ u n = 0 ∧ raw Z W ρ u n*totalCharge (h+n) b = 0 := by
  induction n with
  | zero => exact hρ b
  | succ n ih =>
    have hh := retainedCross_conservation (fun i => ((difference Z n i).eval u)⁻¹)
      (fun i => ((difference W n i).eval u)⁻¹) (raw Z W ρ u n) b ih.1 ih.2
    constructor
    · change totalCharge (h+n+1) b * ((1/2 : ℂ) • retainedCross
        (fun i => ((difference Z n i).eval u)⁻¹)
        (fun i => ((difference W n i).eval u)⁻¹) (raw Z W ρ u n)) = 0
      rw [Matrix.mul_smul,hh.1,smul_zero]
    · change ((1/2 : ℂ) • retainedCross
        (fun i => ((difference Z n i).eval u)⁻¹)
        (fun i => ((difference W n i).eval u)⁻¹) (raw Z W ρ u n)) * totalCharge (h+n+1) b = 0
      rw [Matrix.smul_mul,hh.2,smul_zero]

theorem metric_eq_raw {h : ℕ} (Z W : Coordinates h) (ρ : StateMatrix h) (u : ℂ)
    (hρ : ∀ b, totalCharge h b*ρ = 0 ∧ ρ*totalCharge h b = 0) (n : ℕ)
    (hl : Legal Z W n u) : metric Z W ρ u n = raw Z W ρ u n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hp : Legal Z W n u := fun k i => hl k.castSucc i
    rw [metric, ih hp, retainedMetric_eq_cross _ _ _ _ _
      (fun i => by simpa only [difference, eval_sub] using (hl ⟨n,by omega⟩ i).1)
      (fun i => by simpa only [difference, eval_sub] using (hl ⟨n,by omega⟩ i).2)
      (raw_conservation Z W ρ u hρ n)]
    simp only [raw, difference, eval_sub, one_div]

def commonDenominator {h : ℕ} (Z W : Coordinates h) : ℕ → ℂ[X]
  | 0 => 1
  | n+1 => denominator (difference Z n) (difference W n) * commonDenominator Z W n

def numerator {h : ℕ} (Z W : Coordinates h) (ρ : StateMatrix h) :
    (n : ℕ) → PolynomialState (h+n)
  | 0 => fun x y => C (ρ x y)
  | n+1 => fun x y => C (1/2 : ℂ) * polynomialNumerator (difference Z n) (difference W n)
      (numerator Z W ρ n) x y

def traceNumerator {h : ℕ} (Z W : Coordinates h) (ρ : StateMatrix h) (n : ℕ) : ℂ[X] :=
  ∑ x, numerator Z W ρ n x x

theorem numerator_eval {h : ℕ} (Z W : Coordinates h) (ρ : StateMatrix h) (u : ℂ) (n : ℕ)
    (hl : Legal Z W n u) : evalState (numerator Z W ρ n) u =
      (commonDenominator Z W n).eval u • raw Z W ρ u n := by
  induction n with
  | zero => ext x y; simp [numerator, evalState, commonDenominator, raw]
  | succ n ih =>
    have hp : Legal Z W n u := fun k i => hl k.castSucc i
    have hs : evalState (numerator Z W ρ (n+1)) u =
        (1/2 : ℂ) • evalState (polynomialNumerator (difference Z n) (difference W n)
          (numerator Z W ρ n)) u := by
      ext x y
      simp [numerator, evalState]
    rw [hs, polynomialNumerator_eval (difference Z n) (difference W n) (numerator Z W ρ n) u
      (fun i => (hl ⟨n,by omega⟩ i).1) (fun i => (hl ⟨n,by omega⟩ i).2), ih hp,
      CurrentPolynomialEvolution.retainedCross_density_scale]
    simp only [raw, commonDenominator, eval_mul, smul_smul]
    congr 1
    ring

theorem traceNumerator_metric_eval {h : ℕ} (Z W : Coordinates h) (ρ : StateMatrix h)
    (u : ℂ) (n : ℕ) (hρ : ∀ b, totalCharge h b*ρ = 0 ∧ ρ*totalCharge h b = 0)
    (hl : Legal Z W n u) : (traceNumerator Z W ρ n).eval u =
      (commonDenominator Z W n).eval u * Matrix.trace (metric Z W ρ u n) := by
  have ht := congrArg Matrix.trace (numerator_eval Z W ρ u n hl)
  rw [Matrix.trace_smul, ← metric_eq_raw Z W ρ u hρ n hl] at ht
  simpa only [traceNumerator, eval_finsetSum, Matrix.trace, Matrix.diag_apply, evalState, smul_eq_mul] using ht

theorem commonDenominator_legal_iff {h : ℕ} (Z W : Coordinates h) (u : ℂ) (n : ℕ) :
    (commonDenominator Z W n).eval u ≠ 0 ↔ Legal Z W n u := by
  induction n with
  | zero => simp [commonDenominator, Legal]
  | succ n ih =>
    simp only [commonDenominator, denominator, eval_mul, eval_prod, mul_ne_zero_iff,
      Finset.prod_ne_zero_iff, Finset.mem_univ, forall_true_left, ih]
    constructor
    · rintro ⟨⟨hZ,hW⟩,hp⟩ k i
      by_cases hk : k.val < n
      · exact hp ⟨k.val,hk⟩ i
      · have he : k = Fin.last n := Fin.ext (by simp; omega)
        subst k
        exact ⟨hZ i,hW i⟩
    · intro hl
      exact ⟨⟨fun i => (hl ⟨n,by omega⟩ i).1,fun i => (hl ⟨n,by omega⟩ i).2⟩,
        fun k i => hl k.castSucc i⟩

def degreeBudget (h d : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => 2*(h+n)*d + degreeBudget h d n

theorem difference_degree {h : ℕ} (Z : Coordinates h) (d : ℕ)
    (hZ : ∀ i, (Z i).natDegree ≤ d) (k : ℕ) (i : Fin (h+k)) :
    (difference Z k i).natDegree ≤ d := by
  simpa [difference] using natDegree_sub_le_of_le (hZ (.inr k)) (hZ (earlierLabel i))

theorem commonDenominator_degree {h : ℕ} (Z W : Coordinates h) (d : ℕ)
    (hZ : ∀ i, (Z i).natDegree ≤ d) (hW : ∀ i, (W i).natDegree ≤ d) (n : ℕ) :
    (commonDenominator Z W n).natDegree ≤ degreeBudget h d n := by
  induction n with
  | zero => simp [commonDenominator, degreeBudget]
  | succ n ih =>
      exact natDegree_mul_le_of_le
        (denominator_degree_bound _ _ d (difference_degree Z d hZ n) (difference_degree W d hW n)) ih

theorem numerator_degree {h : ℕ} (Z W : Coordinates h) (ρ : StateMatrix h) (d : ℕ)
    (hZ : ∀ i, (Z i).natDegree ≤ d) (hW : ∀ i, (W i).natDegree ≤ d) (n : ℕ)
    (x y : StateConfiguration (h+n)) : (numerator Z W ρ n x y).natDegree ≤ degreeBudget h d n := by
  induction n with
  | zero => simp [numerator, degreeBudget]
  | succ n ih =>
    have hb := polynomialNumerator_degree (difference Z n) (difference W n) (numerator Z W ρ n)
      d (degreeBudget h d n) (difference_degree Z d hZ n) (difference_degree W d hW n) ih x y
    exact (natDegree_C_mul_le _ _).trans hb

theorem degreeBudget_bound (h d n : ℕ) : degreeBudget h d n ≤ 2*(h+n)*n*d := by
  induction n with
  | zero => simp [degreeBudget]
  | succ n ih => rw [degreeBudget]; nlinarith

theorem traceNumerator_degree {h : ℕ} (Z W : Coordinates h) (ρ : StateMatrix h) (d : ℕ)
    (hZ : ∀ i, (Z i).natDegree ≤ d) (hW : ∀ i, (W i).natDegree ≤ d) (n : ℕ) :
    (traceNumerator Z W ρ n).natDegree ≤ 2*(h+n)*n*d :=
  (natDegree_sum_le_of_forall_le _ _ (fun x _ => numerator_degree Z W ρ d hZ hW n x x)).trans
    (degreeBudget_bound h d n)

#print axioms metric_eq_raw
#print axioms numerator_eval
#print axioms traceNumerator_metric_eval
#print axioms commonDenominator_legal_iff
#print axioms commonDenominator_degree
#print axioms traceNumerator_degree
end Color.PolynomialCurrentPath
