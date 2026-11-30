import GluonHardness.PolynomialCurrentPath
import GluonHardness.LegalIntegerNodes

/-! Exact finite real-slice continuation of the actual hierarchy metric-current sample. -/
noncomputable section
namespace Color.RealSliceCurrent
open Polynomial AngularHierarchy CurrentDenominator DipoleWordBounds DepolarizationMixing
open ColorConservation RealSliceCoordinates
open scoped BigOperators

def target {h : ℕ} (hard : Fin h → ℂ) (parent : ∀ k : ℕ, Fin h ⊕ Fin k) (u : ℂ)
    (i : Fin h ⊕ ℕ) : ℂ := (coordinate hard parent i).eval u

def Zpath {h : ℕ} (hardZ hardW : Fin h → ℂ)
    (parentZ parentW : ∀ k : ℕ, Fin h ⊕ Fin k) (u : ℂ) : PolynomialCurrentPath.Coordinates h :=
  fun i => path (target hardZ parentZ u i) (target hardW parentW u i)

def Wpath {h : ℕ} (hardZ hardW : Fin h → ℂ)
    (parentZ parentW : ∀ k : ℕ, Fin h ⊕ Fin k) (u : ℂ) : PolynomialCurrentPath.Coordinates h :=
  Zpath hardW hardZ parentW parentZ u

theorem target_earlier {h k : ℕ} (hard : Fin h → ℂ) (parent : ∀ k : ℕ, Fin h ⊕ Fin k)
    (u : ℂ) (i : Fin (h+k)) : target hard parent u (PolynomialCurrentPath.earlierLabel i) =
      MetricCurrentEvolution.earlier hard parent k u i := by
  unfold target PolynomialCurrentPath.earlierLabel MetricCurrentEvolution.earlier
  cases finSumFinEquiv.symm i <;> rfl

theorem Zpath_at_I {h : ℕ} (hardZ hardW : Fin h → ℂ)
    (parentZ parentW : ∀ k : ℕ, Fin h ⊕ Fin k) (u : ℂ) (i : Fin h ⊕ ℕ) :
    (Zpath hardZ hardW parentZ parentW u i).eval Complex.I = target hardZ parentZ u i :=
  path_at_I _ _

theorem Wpath_at_I {h : ℕ} (hardZ hardW : Fin h → ℂ)
    (parentZ parentW : ∀ k : ℕ, Fin h ⊕ Fin k) (u : ℂ) (i : Fin h ⊕ ℕ) :
    (Wpath hardZ hardW parentZ parentW u i).eval Complex.I = target hardW parentW u i :=
  path_at_I _ _

theorem path_legal_at_I {h : ℕ} (hardZ hardW : Fin h → ℂ)
    (parentZ parentW : ∀ k : ℕ, Fin h ⊕ Fin k) (u : ℂ) (n : ℕ)
    (hl : MetricCurrentEvolution.Legal hardZ hardW parentZ parentW n u) :
    PolynomialCurrentPath.Legal (Zpath hardZ hardW parentZ parentW u)
      (Wpath hardZ hardW parentZ parentW u) n Complex.I := by
  intro k i
  simp only [PolynomialCurrentPath.difference, eval_sub, Zpath_at_I, Wpath_at_I]
  rw [target_earlier, target_earlier]
  simpa only [target, coordinate, MetricCurrentEvolution.emitted] using hl k i

theorem metric_at_I {h : ℕ} (hardZ hardW : Fin h → ℂ)
    (parentZ parentW : ∀ k : ℕ, Fin h ⊕ Fin k) (ρ : StateMatrix h) (u : ℂ) (n : ℕ) :
    PolynomialCurrentPath.metric (Zpath hardZ hardW parentZ parentW u)
      (Wpath hardZ hardW parentZ parentW u) ρ Complex.I n =
      MetricCurrentEvolution.metricEvolution hardZ hardW parentZ parentW ρ n u := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [PolynomialCurrentPath.metric, MetricCurrentEvolution.metricEvolution,
      Zpath_at_I, Wpath_at_I, ih]
    simp_rw [target_earlier]
    rfl

theorem path_real_slice {h : ℕ} (hardZ hardW : Fin h → ℂ)
    (parentZ parentW : ∀ k : ℕ, Fin h ⊕ Fin k) (u : ℂ) (s : ℝ) (i : Fin h ⊕ ℕ) :
    (Wpath hardZ hardW parentZ parentW u i).eval (s : ℂ) =
      star ((Zpath hardZ hardW parentZ parentW u i).eval (s : ℂ)) :=
  path_real_conjugate _ _ s

theorem seed_hard_constant (parentZ parentW : ∀ k : ℕ, Fin 4 ⊕ Fin k) (u : ℂ) (i : Fin 4) :
    Zpath SeedAngularCurrent.hardZ SeedAngularCurrent.hardW parentZ parentW u (.inl i) =
      C (SeedAngularCurrent.hardZ i) ∧
    Wpath SeedAngularCurrent.hardZ SeedAngularCurrent.hardW parentZ parentW u (.inl i) =
      C (SeedAngularCurrent.hardW i) := by
  simpa only [Zpath, Wpath, target, coordinate, eval_C] using
    And.intro (seed_Z_constant i) (seed_W_constant i)

def sampleCount (h n : ℕ) := 2*(h+n)*n+1

def recovered {h : ℕ} (Z W : PolynomialCurrentPath.Coordinates h) (n : ℕ)
    (nodes values : Fin (sampleCount h n) → ℂ) : ℂ :=
  (Lagrange.interpolate Finset.univ nodes
    (fun i => (PolynomialCurrentPath.commonDenominator Z W n).eval (nodes i)*values i)).eval Complex.I /
    (PolynomialCurrentPath.commonDenominator Z W n).eval Complex.I

theorem recover_metric_at_I {h : ℕ} (Z W : PolynomialCurrentPath.Coordinates h)
    (ρ : StateMatrix h) (n : ℕ) (hZ : ∀ i, (Z i).natDegree ≤ 1) (hW : ∀ i, (W i).natDegree ≤ 1)
    (hρ : ∀ b, totalCharge h b*ρ = 0 ∧ ρ*totalCharge h b = 0)
    (hlI : PolynomialCurrentPath.Legal Z W n Complex.I)
    (nodes : Fin (sampleCount h n) → ℂ) (hi : Function.Injective nodes)
    (hl : ∀ i, PolynomialCurrentPath.Legal Z W n (nodes i)) :
    recovered Z W n nodes (fun i => Matrix.trace (PolynomialCurrentPath.metric Z W ρ (nodes i) n)) =
      Matrix.trace (PolynomialCurrentPath.metric Z W ρ Complex.I n) := by
  have hp : PolynomialCurrentPath.traceNumerator Z W ρ n =
      Lagrange.interpolate Finset.univ nodes (fun i =>
        (PolynomialCurrentPath.commonDenominator Z W n).eval (nodes i)*
        Matrix.trace (PolynomialCurrentPath.metric Z W ρ (nodes i) n)) := by
    apply Lagrange.eq_interpolate_of_eval_eq _ (fun i _ j _ hij => hi hij)
    · simp only [Finset.card_univ, Fintype.card_fin]
      calc
        _ ≤ ((PolynomialCurrentPath.traceNumerator Z W ρ n).natDegree : WithBot ℕ) := degree_le_natDegree
        _ < (sampleCount h n : WithBot ℕ) := by
          exact_mod_cast Nat.lt_succ_of_le (by simpa using PolynomialCurrentPath.traceNumerator_degree Z W ρ 1 hZ hW n)
    · intro i _
      exact PolynomialCurrentPath.traceNumerator_metric_eval Z W ρ (nodes i) n hρ (hl i)
  unfold recovered
  rw [← hp, PolynomialCurrentPath.traceNumerator_metric_eval Z W ρ Complex.I n hρ hlI]
  exact mul_div_cancel_left₀ _ ((PolynomialCurrentPath.commonDenominator_legal_iff Z W Complex.I n).mpr hlI)

theorem exists_real_slice_nodes {h : ℕ} (hardZ hardW : Fin h → ℂ)
    (parentZ parentW : ∀ k : ℕ, Fin h ⊕ Fin k) (ρ : StateMatrix h) (u : ℂ) (n : ℕ)
    (hρ : ∀ b, totalCharge h b*ρ = 0 ∧ ρ*totalCharge h b = 0)
    (hlu : MetricCurrentEvolution.Legal hardZ hardW parentZ parentW n u) :
    let Z := Zpath hardZ hardW parentZ parentW u
    let W := Wpath hardZ hardW parentZ parentW u
    ∃ nodes : Fin (sampleCount h n) → ℂ, Function.Injective nodes ∧
      (∀ i, PolynomialCurrentPath.Legal Z W n (nodes i)) ∧
      (∀ i, ∃ j : ℕ, j ≤ 2*sampleCount h n ∧ nodes i = (j : ℂ)) ∧
      recovered Z W n nodes (fun i => Matrix.trace (PolynomialCurrentPath.metric Z W ρ (nodes i) n)) =
        Matrix.trace (MetricCurrentEvolution.metricEvolution hardZ hardW parentZ parentW ρ n u) := by
  let Z := Zpath hardZ hardW parentZ parentW u
  let W := Wpath hardZ hardW parentZ parentW u
  have hZ : ∀ i, (Z i).natDegree ≤ 1 := fun i => path_degree _ _
  have hW : ∀ i, (W i).natDegree ≤ 1 := fun i => path_degree _ _
  have hI : PolynomialCurrentPath.Legal Z W n Complex.I := path_legal_at_I hardZ hardW parentZ parentW u n hlu
  have heI : (PolynomialCurrentPath.commonDenominator Z W n).eval Complex.I ≠ 0 :=
    (PolynomialCurrentPath.commonDenominator_legal_iff Z W Complex.I n).mpr hI
  have hD : PolynomialCurrentPath.commonDenominator Z W n ≠ 0 := by
    intro he
    simp [he] at heI
  have hd : (PolynomialCurrentPath.commonDenominator Z W n).natDegree ≤ 2*(h+n)*n := by
    simpa using (PolynomialCurrentPath.commonDenominator_degree Z W 1 hZ hW n).trans
      (PolynomialCurrentPath.degreeBudget_bound h 1 n)
  obtain ⟨nodes,hi,hn⟩ := LegalIntegerNodes.bounded_nodes _ hD (2*(h+n)*n) hd
  have hl : ∀ i, PolynomialCurrentPath.Legal Z W n (nodes i) := fun i =>
    (PolynomialCurrentPath.commonDenominator_legal_iff Z W (nodes i) n).mp (hn i).1
  refine ⟨nodes,hi,hl,?_,?_⟩
  · intro i
    obtain ⟨j,hj,he⟩ := (hn i).2
    exact ⟨j+1,by dsimp [sampleCount]; omega,he⟩
  · rw [recover_metric_at_I Z W ρ n hZ hW hρ hI nodes hi hl]
    rw [metric_at_I]

theorem legal_direction_dot_ne_zero {h : ℕ} (Z W : PolynomialCurrentPath.Coordinates h)
    (n : ℕ) (s : ℂ) (hl : PolynomialCurrentPath.Legal Z W n s)
    (k : Fin n) (i : Fin (h+k.val)) :
    SoftCurrentKernel.dot
      (SoftCurrentKernel.direction ((Z (.inr k.val)).eval s) ((W (.inr k.val)).eval s))
      (SoftCurrentKernel.direction ((Z (PolynomialCurrentPath.earlierLabel i)).eval s)
        ((W (PolynomialCurrentPath.earlierLabel i)).eval s)) ≠ 0 := by
  rw [SoftCurrentKernel.direction_dot]
  have hh := hl k i
  simp only [PolynomialCurrentPath.difference, eval_sub] at hh
  exact mul_ne_zero (mul_ne_zero (by norm_num) hh.1) hh.2

theorem seed_real_slice_recovery (parentZ parentW : ∀ k : ℕ, Fin 4 ⊕ Fin k)
    (u : ℂ) (n : ℕ)
    (hlu : MetricCurrentEvolution.Legal SeedAngularCurrent.hardZ SeedAngularCurrent.hardW
      parentZ parentW n u) :
    let Z := Zpath SeedAngularCurrent.hardZ SeedAngularCurrent.hardW parentZ parentW u
    let W := Wpath SeedAngularCurrent.hardZ SeedAngularCurrent.hardW parentZ parentW u
    ∃ nodes : Fin (sampleCount 4 n) → ℂ, Function.Injective nodes ∧
      (∀ i, PolynomialCurrentPath.Legal Z W n (nodes i)) ∧
      (∀ i, ∃ j : ℕ, j ≤ 2*sampleCount 4 n ∧ nodes i = (j : ℂ)) ∧
      recovered Z W n nodes (fun i =>
        Matrix.trace (PolynomialCurrentPath.metric Z W FourGluonSeed.seed (nodes i) n)) =
        Matrix.trace (MetricCurrentEvolution.metricEvolution SeedAngularCurrent.hardZ
          SeedAngularCurrent.hardW parentZ parentW FourGluonSeed.seed n u) :=
  exists_real_slice_nodes SeedAngularCurrent.hardZ SeedAngularCurrent.hardW parentZ parentW
    FourGluonSeed.seed u n seed_color_conservation hlu

#print axioms legal_direction_dot_ne_zero
#print axioms seed_real_slice_recovery
#print axioms metric_at_I
#print axioms path_real_slice
#print axioms seed_hard_constant
#print axioms recover_metric_at_I
#print axioms exists_real_slice_nodes
end Color.RealSliceCurrent
