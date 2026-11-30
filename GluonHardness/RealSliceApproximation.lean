import GluonHardness.RealSliceBounds
import GluonHardness.CurrentPrecision

/-! Absolute-error bounds for real-slice interpolation evaluated at i. -/
noncomputable section
namespace Color.RealSliceApproximation
open Polynomial RealSliceCoordinates RealSliceCurrent RealSliceGaussian RealSliceBounds SeedAngularCurrent
open CurrentInterpolationError
open scoped BigOperators

theorem basis_at_I_bound {ι : Type*} [DecidableEq ι] (s : Finset ι) (v : ι → ℂ) (i : ι)
    (M : ℝ) (hM : 0 ≤ M) (hv : ∀ j ∈ s, ‖v j‖ ≤ M)
    (hsep : ∀ j ∈ s, j ≠ i → ‖(v i-v j)⁻¹‖ ≤ 1) :
    ‖(Lagrange.basis s v i).eval Complex.I‖ ≤ (1+M)^s.card := by
  simp only [Lagrange.basis, eval_prod, norm_prod]
  have hb : ∀ j ∈ s.erase i, ‖(Lagrange.basisDivisor (v i) (v j)).eval Complex.I‖ ≤ 1+M := by
    intro j hj
    simp only [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X, norm_mul]
    have hn : ‖Complex.I-v j‖ ≤ 1+M := (norm_sub_le _ _).trans (by simpa using add_le_add_left (hv j (Finset.mem_erase.mp hj).2) 1)
    exact (mul_le_mul (hsep j (Finset.mem_erase.mp hj).2 (Finset.mem_erase.mp hj).1) hn (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hp := Finset.prod_le_prod₀ (fun j (_ : j ∈ s.erase i) => norm_nonneg ((Lagrange.basisDivisor (v i) (v j)).eval Complex.I)) hb
  apply (by simpa using hp : (∏ j ∈ s.erase i, ‖(Lagrange.basisDivisor (v i) (v j)).eval Complex.I‖) ≤ (1+M)^(s.erase i).card).trans
  exact pow_le_pow_right₀ (by linarith) Finset.card_erase_le

theorem weighted_eval_error {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (v weights values exactValues : ι → ℂ) (M H ε : ℝ)
    (hM : 0 ≤ M) (hH : 0 ≤ H) (hε : 0 ≤ ε)
    (hv : ∀ j ∈ s, ‖v j‖ ≤ M)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, j ≠ i → ‖(v i-v j)⁻¹‖ ≤ 1)
    (hw : ∀ i ∈ s, ‖weights i‖ ≤ H)
    (he : ∀ i ∈ s, ‖values i-exactValues i‖ ≤ ε) :
    ‖(Lagrange.interpolate s v (fun i => weights i*values i)).eval Complex.I -
      (Lagrange.interpolate s v (fun i => weights i*exactValues i)).eval Complex.I‖ ≤
      s.card*(H*ε)*(1+M)^s.card := by
  rw [← eval_sub, ← map_sub, Lagrange.interpolate_apply, eval_finsetSum]
  calc
    _ ≤ ∑ i ∈ s, ‖(C (weights i*values i-weights i*exactValues i)*Lagrange.basis s v i).eval Complex.I‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ s, H*ε*(1+M)^s.card := by
      apply Finset.sum_le_sum
      intro i hi
      simp only [eval_mul, eval_C, ← mul_sub, norm_mul]
      exact mul_le_mul (mul_le_mul (hw i hi) (he i hi) (norm_nonneg _) hH)
        (basis_at_I_bound s v i M hM hv (hsep i hi)) (norm_nonneg _) (mul_nonneg hH hε)
    _ = _ := by simp [mul_assoc]

def guard (n J : ℕ) : ℕ :=
  CurrentPrecision.guard 0 (sampleCount 4 n) (RealSliceBounds.denominatorGuard n J (2*sampleCount 4 n))

theorem recovered_error (parentZ parentW : ∀ k : ℕ, Fin 4 ⊕ Fin k) (n j J : ℕ) (hj : j ≤ J)
    (hlu : MetricCurrentEvolution.Legal hardZ hardW parentZ parentW n (j : ℂ))
    (nodes values : Fin (sampleCount 4 n) → ℂ) (hi : Function.Injective nodes)
    (hl : ∀ i, PolynomialCurrentPath.Legal (Zpath hardZ hardW parentZ parentW j)
      (Wpath hardZ hardW parentZ parentW j) n (nodes i))
    (hn : ∀ i, ∃ s : ℕ, s ≤ 2*sampleCount 4 n ∧ nodes i = (s : ℂ))
    (L k : ℕ) (hk : L+guard n J ≤ k)
    (he : ∀ i, ‖values i-Matrix.trace (PolynomialCurrentPath.metric
      (Zpath hardZ hardW parentZ parentW j) (Wpath hardZ hardW parentZ parentW j)
      FourGluonSeed.seed (nodes i) n)‖ ≤ (1/2 : ℝ)^k) :
    ‖recovered (Zpath hardZ hardW parentZ parentW j) (Wpath hardZ hardW parentZ parentW j) n nodes values -
      Matrix.trace (MetricCurrentEvolution.metricEvolution hardZ hardW parentZ parentW FourGluonSeed.seed n j)‖ ≤
      (1/2 : ℝ)^L := by
  let Z := Zpath hardZ hardW parentZ parentW (j : ℂ)
  let W := Wpath hardZ hardW parentZ parentW (j : ℂ)
  let N := sampleCount 4 n
  let b := RealSliceBounds.denominatorGuard n J (2*N)
  have hnodes : ∀ i ∈ (Finset.univ : Finset (Fin N)), ‖nodes i‖ ≤ 2*(N : ℝ) := by
    intro i _
    obtain ⟨s,hs,he⟩ := hn i
    rw [he, Complex.norm_natCast]
    exact_mod_cast hs
  have hsep : ∀ i ∈ (Finset.univ : Finset (Fin N)), ∀ r ∈ Finset.univ,
      r ≠ i → ‖(nodes i-nodes r)⁻¹‖ ≤ 1 := by
    intro i _ r _ hri
    obtain ⟨a,_,ha⟩ := hn i
    obtain ⟨b,_,hb⟩ := hn r
    rw [ha,hb]
    apply natural_node_spacing
    intro hab
    apply hri
    apply hi
    rw [ha,hb,hab]
  have hD : ∀ i, ‖(PolynomialCurrentPath.commonDenominator Z W n).eval (nodes i)‖ ≤ (2 : ℝ)^b := by
    intro i
    obtain ⟨s,hs,he⟩ := hn i
    rw [he]
    exact seed_denominator_bound parentZ parentW n j J s (2*N) hj hs
  have hexact := recover_metric_at_I Z W FourGluonSeed.seed n (fun _ => path_degree _ _) (fun _ => path_degree _ _)
    ColorConservation.seed_color_conservation (path_legal_at_I hardZ hardW parentZ parentW j n hlu) nodes hi hl
  rw [metric_at_I] at hexact
  rw [← hexact]
  change ‖recovered Z W n nodes values - recovered Z W n nodes _‖ ≤ _
  unfold recovered
  rw [← sub_div, norm_div]
  have ht := weighted_eval_error Finset.univ nodes
    (fun i => (PolynomialCurrentPath.commonDenominator Z W n).eval (nodes i)) values
    (fun i => Matrix.trace (PolynomialCurrentPath.metric Z W FourGluonSeed.seed (nodes i) n))
    (2*(N : ℝ)) ((2 : ℝ)^b) ((1/2 : ℝ)^k) (by positivity) (by positivity) (by positivity)
    hnodes hsep (fun i _ => hD i) (fun i _ => he i)
  have hlow := seed_path_denominator_lower parentZ parentW j n hlu
  apply (div_le_self (norm_nonneg _) hlow).trans
  apply ht.trans
  have hd := CurrentPrecision.error_le_dyadic 0 N b L k hk
  simpa only [Finset.card_univ, Fintype.card_fin] using (show
    (N : ℝ)*((2 : ℝ)^b*(1/2 : ℝ)^k)*(1+2*(N : ℝ))^N ≤ (1/2 : ℝ)^L by
      convert hd using 1; ring)

theorem exists_approximate_real_slice_nodes (parentZ parentW : ∀ k : ℕ, Fin 4 ⊕ Fin k)
    (n j J L : ℕ) (hj : j ≤ J)
    (hlu : MetricCurrentEvolution.Legal hardZ hardW parentZ parentW n (j : ℂ)) :
    let Z := Zpath hardZ hardW parentZ parentW (j : ℂ)
    let W := Wpath hardZ hardW parentZ parentW (j : ℂ)
    ∃ nodes : Fin (sampleCount 4 n) → ℂ, Function.Injective nodes ∧
      (∀ i, PolynomialCurrentPath.Legal Z W n (nodes i)) ∧
      (∀ i, ∃ s : ℕ, s ≤ 2*sampleCount 4 n ∧ nodes i = (s : ℂ)) ∧
      ∀ values : Fin (sampleCount 4 n) → ℂ,
        (∀ i, ‖values i-Matrix.trace (PolynomialCurrentPath.metric Z W FourGluonSeed.seed (nodes i) n)‖ ≤
          (1/2 : ℝ)^(L+guard n J)) →
        ‖recovered Z W n nodes values-
          Matrix.trace (MetricCurrentEvolution.metricEvolution hardZ hardW parentZ parentW FourGluonSeed.seed n j)‖ ≤
          (1/2 : ℝ)^L := by
  obtain ⟨nodes,hi,hl,hn,_⟩ := seed_real_slice_recovery parentZ parentW (j : ℂ) n hlu
  refine ⟨nodes,hi,hl,hn,?_⟩
  intro values he
  exact recovered_error parentZ parentW n j J hj hlu nodes values hi hl hn L (L+guard n J) le_rfl he

#print axioms exists_approximate_real_slice_nodes
#print axioms weighted_eval_error
#print axioms recovered_error
end Color.RealSliceApproximation
