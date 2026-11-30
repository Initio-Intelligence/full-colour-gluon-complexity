import GluonHardness.BilinearCurrent

/-! Connect the actual metric current to the prescribed angular hierarchy,
keeping every emitted color and proving legality on a punctured neighborhood. -/
noncomputable section
namespace Color.MetricCurrentEvolution
open SoftCurrentKernel AngularCurrentLimit ColorConservation BilinearCurrent
open DipoleWordBounds DepolarizationMixing RetainedGrowth Filter
open scoped Topology BigOperators

def retainedMetric {r : ℕ} (Z W : Fin r → ℂ) (z w : ℂ) (ρ : StateMatrix r) : StateMatrix (r+1) :=
  fun x y => let X := (configurationSuccEquiv r).symm x
             let Y := (configurationSuccEquiv r).symm y
             block (fun i j => kernel (Z i) (W i) (Z j) (W j) z w) ρ X.2 Y.2 X.1 Y.1

theorem retainedMetric_eq_cross {r : ℕ} (Z W : Fin r → ℂ) (z w : ℂ) (ρ : StateMatrix r)
    (hZ : ∀ i, z-Z i ≠ 0) (hW : ∀ i, w-W i ≠ 0)
    (hρ : ∀ b, totalCharge r b*ρ = 0 ∧ ρ*totalCharge r b = 0) :
    retainedMetric Z W z w ρ = (1/2 : ℂ) •
      retainedCross (fun i => 1/(z-Z i)) (fun i => 1/(w-W i)) ρ := by
  ext x y
  exact congrFun (congrFun (chiral_block Z W z w ρ
    ((configurationSuccEquiv r).symm x).2 ((configurationSuccEquiv r).symm y).2 hZ hW
    (hρ _).1 (hρ _).2) ((configurationSuccEquiv r).symm x).1) ((configurationSuccEquiv r).symm y).1

def earlier {h : ℕ} (hard : Fin h → ℂ) (parent : ∀ k : ℕ, Fin h ⊕ Fin k)
    (k : ℕ) (u : ℂ) (i : Fin (h+k)) : ℂ :=
  (AngularHierarchy.earlierCoordinate hard parent (finSumFinEquiv.symm i)).eval u

def emitted {h : ℕ} (hard : Fin h → ℂ) (parent : ∀ k : ℕ, Fin h ⊕ Fin k)
    (k : ℕ) (u : ℂ) : ℂ := (AngularHierarchy.softCoordinate hard parent k).eval u

def Legal {h : ℕ} (hardZ hardW : Fin h → ℂ)
    (parentZ parentW : ∀ k : ℕ, Fin h ⊕ Fin k) (n : ℕ) (u : ℂ) : Prop :=
  ∀ k : Fin n, ∀ i : Fin (h+k.val),
    emitted hardZ parentZ k.val u-earlier hardZ parentZ k.val u i ≠ 0 ∧
    emitted hardW parentW k.val u-earlier hardW parentW k.val u i ≠ 0

def metricEvolution {h : ℕ} (hardZ hardW : Fin h → ℂ)
    (parentZ parentW : ∀ k : ℕ, Fin h ⊕ Fin k) (ρ₀ : StateMatrix h) :
    (n : ℕ) → ℂ → StateMatrix (h+n)
  | 0,_ => ρ₀
  | n+1,u => retainedMetric (earlier hardZ parentZ n u) (earlier hardW parentW n u)
      (emitted hardZ parentZ n u) (emitted hardW parentW n u)
      (metricEvolution hardZ hardW parentZ parentW ρ₀ n u)

theorem metricEvolution_eq_raw {h : ℕ} (hardZ hardW : Fin h → ℂ)
    (parentZ parentW : ∀ k : ℕ, Fin h ⊕ Fin k) (ρ₀ : StateMatrix h)
    (hρ : ∀ b, totalCharge h b*ρ₀ = 0 ∧ ρ₀*totalCharge h b = 0) (n : ℕ) (u : ℂ) :
    Legal hardZ hardW parentZ parentW n u →
      metricEvolution hardZ hardW parentZ parentW ρ₀ n u =
        rawEvolution hardZ hardW parentZ parentW ρ₀ n u := by
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hl
    have hn : Legal hardZ hardW parentZ parentW n u := fun k i => hl k.castSucc i
    rw [metricEvolution,ih hn,retainedMetric_eq_cross _ _ _ _ _
      (fun i => (hl ⟨n,by omega⟩ i).1) (fun i => (hl ⟨n,by omega⟩ i).2)
      (rawEvolution_conservation hardZ hardW parentZ parentW ρ₀ hρ n u)]
    rfl

theorem polynomial_eventually_ne_zero (p : Polynomial ℂ) (hp : p ≠ 0) :
    ∀ᶠ u in 𝓝[≠] (0 : ℂ), p.eval u ≠ 0 := by
  obtain ⟨q,hq,hq0⟩ := AngularLimit.factor_trailing p hp
  have hqev : ∀ᶠ u in 𝓝[≠] (0 : ℂ), q.eval u ≠ 0 :=
    ((q.continuous.tendsto 0).mono_left nhdsWithin_le_nhds).eventually_ne hq0
  filter_upwards [self_mem_nhdsWithin,hqev] with u hu hqu
  have hu0 : u ≠ 0 := by simpa using hu
  rw [hq,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X]
  exact mul_ne_zero (pow_ne_zero _ hu0) hqu

theorem eventually_legal {h : ℕ} (hardZ hardW : Fin h → ℂ)
    (parentZ parentW : ∀ k : ℕ, Fin h ⊕ Fin k) (n : ℕ) :
    ∀ᶠ u in 𝓝[≠] (0 : ℂ), Legal hardZ hardW parentZ parentW n u := by
  unfold Legal
  apply eventually_all.mpr
  intro k
  apply eventually_all.mpr
  intro i
  have hz := polynomial_eventually_ne_zero _
    (AngularHierarchy.recursive_difference_ne_zero hardZ parentZ k.val (finSumFinEquiv.symm i))
  have hw := polynomial_eventually_ne_zero _
    (AngularHierarchy.recursive_difference_ne_zero hardW parentW k.val (finSumFinEquiv.symm i))
  simpa only [Polynomial.eval_sub,emitted,earlier] using hz.and hw

/-- Actual metric-current evolution has the prescribed-parent scaled limit.
The state is retained in full throughout gauge cancellation. -/
theorem scaled_metricEvolution_tendsto {h : ℕ} (hardZ hardW : Fin h → ℂ)
    (parentZ parentW : ∀ k : ℕ, Fin h ⊕ Fin k) (ρ₀ : StateMatrix h)
    (hρ : ∀ b, totalCharge h b*ρ₀ = 0 ∧ ρ₀*totalCharge h b = 0)
    (hZ : Function.Injective hardZ) (hW : Function.Injective hardW) (n : ℕ) :
    Tendsto (fun u => ((2 : ℂ)^n*u^(n*(n+1))) • metricEvolution hardZ hardW parentZ parentW ρ₀ n u)
      (𝓝[≠] 0) (𝓝 (selectedEvolution parentZ parentW ρ₀ n)) := by
  apply (scaled_rawEvolution_tendsto hardZ hardW parentZ parentW ρ₀ hZ hW n).congr'
  filter_upwards [eventually_legal hardZ hardW parentZ parentW n] with u hu
  rw [metricEvolution_eq_raw hardZ hardW parentZ parentW ρ₀ hρ n u hu]

#print axioms retainedMetric_eq_cross
#print axioms metricEvolution_eq_raw
#print axioms eventually_legal
#print axioms scaled_metricEvolution_tendsto
end Color.MetricCurrentEvolution
