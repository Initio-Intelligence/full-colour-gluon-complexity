import GluonHardness.RealSliceGaussian

/-! Explicit coordinate and denominator magnitude bounds for real-slice continuation. -/
noncomputable section
namespace Color.RealSliceBounds
open Polynomial RealSliceCurrent RealSliceCoordinates RealSliceGaussian CurrentGaussianBounds
open CurrentDenominatorBounds CurrentDenominator SeedAngularCurrent
open scoped BigOperators

def labelHeight {h : ℕ} : Fin h ⊕ ℕ → ℕ
  | .inl _ => 0
  | .inr k => k+1

theorem target_bound {h : ℕ} (hard : Fin h → ℂ) (parent : ∀ k : ℕ, Fin h ⊕ Fin k)
    (hh : ∀ i, ‖hard i‖ ≤ 1) (u : ℂ) (i : Fin h ⊕ ℕ) :
    ‖target hard parent u i‖ ≤ coordinateBound (labelHeight i) u := by
  cases i with
  | inl i => simpa [target, AngularHierarchy.coordinate, labelHeight, coordinateBound] using hh i
  | inr k => exact softCoordinate_eval_bound hard parent hh k u

theorem target_integer_bound {h : ℕ} (hard : Fin h → ℂ) (parent : ∀ k : ℕ, Fin h ⊕ Fin k)
    (hh : ∀ i, ‖hard i‖ ≤ 1) (n j J : ℕ) (hj : j ≤ J)
    (i : Fin h ⊕ ℕ) (hi : labelHeight i ≤ n) :
    ‖target hard parent j i‖ ≤ ((n : ℝ)+1)*(1+(J : ℝ))^n := by
  apply ((target_bound hard parent hh j i).trans (coordinateBound_mono (j : ℂ) hi)).trans
  simp only [coordinateBound, Complex.norm_natCast]
  gcongr

theorem path_eval_bound (z w s : ℂ) (H S : ℝ) (hH : 0 ≤ H) (_hS : 0 ≤ S)
    (hz : ‖z‖ ≤ H) (hw : ‖w‖ ≤ H) (hs : ‖s‖ ≤ S) :
    ‖(path z w).eval s‖ ≤ H*(1+S) := by
  have hsum : ‖z+star w‖ ≤ 2*H := (norm_add_le _ _).trans (by simpa [two_mul] using add_le_add hz hw)
  have hsub : ‖z-star w‖ ≤ 2*H := (norm_sub_le _ _).trans (by simpa [two_mul] using add_le_add hz hw)
  have hh := norm_add_le (z+star w) ((-Complex.I)*(z-star w)*s)
  have hp : ‖(-Complex.I)*(z-star w)*s‖ ≤ (2*H)*S := by
    simp only [norm_mul, norm_neg, Complex.norm_I, one_mul]
    exact mul_le_mul hsub hs (norm_nonneg _) (by positivity)
  have he := congrArg norm (path_twice_identity z w s)
  have he' : 2*‖(path z w).eval s‖ ≤ 2*H+(2*H)*S := by
    calc
      _ = ‖z+star w + (-Complex.I)*(z-star w)*s‖ := by simpa using he
      _ ≤ _ := hh.trans (add_le_add hsum hp)
  nlinarith

theorem seed_path_eval_bound (parentZ parentW : ∀ k : ℕ, Fin 4 ⊕ Fin k)
    (n j J s B : ℕ) (hj : j ≤ J) (hs : s ≤ B) (i : Fin 4 ⊕ ℕ) (hi : labelHeight i ≤ n) :
    ‖(Zpath hardZ hardW parentZ parentW j i).eval (s : ℂ)‖ ≤
      (((n : ℝ)+1)*(1+(J : ℝ))^n)*(1+(B : ℝ)) := by
  apply path_eval_bound _ _ _ _ _ (by positivity) (by positivity)
  · exact target_integer_bound hardZ parentZ seed_hardZ_norm n j J hj i hi
  · exact target_integer_bound hardW parentW seed_hardW_norm n j J hj i hi
  · simpa using (show (s : ℝ) ≤ (B : ℝ) by exact_mod_cast hs)

theorem seed_Wpath_eval_bound (parentZ parentW : ∀ k : ℕ, Fin 4 ⊕ Fin k)
    (n j J s B : ℕ) (hj : j ≤ J) (hs : s ≤ B) (i : Fin 4 ⊕ ℕ) (hi : labelHeight i ≤ n) :
    ‖(Wpath hardZ hardW parentZ parentW j i).eval (s : ℂ)‖ ≤
      (((n : ℝ)+1)*(1+(J : ℝ))^n)*(1+(B : ℝ)) := by
  rw [show (s : ℂ) = ((s : ℝ) : ℂ) by simp, path_real_slice, norm_star]
  simpa using seed_path_eval_bound parentZ parentW n j J s B hj hs i hi

theorem earlier_height {h k : ℕ} (i : Fin (h+k)) :
    labelHeight (PolynomialCurrentPath.earlierLabel i) ≤ k := by
  unfold PolynomialCurrentPath.earlierLabel
  cases he : finSumFinEquiv.symm i with
  | inl j => simp [labelHeight]
  | inr j => change j.val+1 ≤ k; omega

def coordinateGuard (n J B : ℕ) : ℕ := n+2+n*(J+1)+(B+1)
def denominatorGuard (n J B : ℕ) : ℕ := coordinateGuard n J B*(2*n*(4+n))

theorem coordinate_dyadic (n J B : ℕ) :
    2*(n+1)*(1+J)^n*(1+B) ≤ (2 : ℕ)^coordinateGuard n J B := by
  have hn : n+1 ≤ 2^(n+1) := (show n+1 < 2^(n+1) from Nat.lt_two_pow_self).le
  have hJ : 1+J ≤ 2^(J+1) := by simpa [Nat.add_comm] using (show J+1 < 2^(J+1) from Nat.lt_two_pow_self).le
  have hB : 1+B ≤ 2^(B+1) := by simpa [Nat.add_comm] using (show B+1 < 2^(B+1) from Nat.lt_two_pow_self).le
  calc
    _ ≤ 2^1*2^(n+1)*(2^(J+1))^n*2^(B+1) := by gcongr; norm_num
    _ = _ := by rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]; congr 1; unfold coordinateGuard; ring

theorem seed_difference_bound (parentZ parentW : ∀ k : ℕ, Fin 4 ⊕ Fin k)
    (n j J s B : ℕ) (hj : j ≤ J) (hs : s ≤ B) (k : ℕ) (hk : k < n) (i : Fin (4+k)) :
    ‖(PolynomialCurrentPath.difference (Zpath hardZ hardW parentZ parentW j) k i).eval (s : ℂ)‖ ≤
      (2 : ℝ)^coordinateGuard n J B ∧
    ‖(PolynomialCurrentPath.difference (Wpath hardZ hardW parentZ parentW j) k i).eval (s : ℂ)‖ ≤
      (2 : ℝ)^coordinateGuard n J B := by
  have hf : labelHeight (.inr k : Fin 4 ⊕ ℕ) ≤ n := by simp [labelHeight]; omega
  have he : labelHeight (PolynomialCurrentPath.earlierLabel i) ≤ n := (earlier_height i).trans (by omega)
  have hc : 2*((((n : ℝ)+1)*(1+(J : ℝ))^n)*(1+(B : ℝ))) ≤ (2 : ℝ)^coordinateGuard n J B := by
    have hn := coordinate_dyadic n J B
    exact_mod_cast (show 2*((n+1)*(1+J)^n*(1+B)) ≤ 2^coordinateGuard n J B by simpa [Nat.mul_assoc] using hn)
  constructor
  · rw [PolynomialCurrentPath.difference, eval_sub]
    apply (norm_sub_le _ _).trans
    have h1 := seed_path_eval_bound parentZ parentW n j J s B hj hs (.inr k) hf
    have h2 := seed_path_eval_bound parentZ parentW n j J s B hj hs _ he
    linarith
  · rw [PolynomialCurrentPath.difference, eval_sub]
    apply (norm_sub_le _ _).trans
    have h1 := seed_Wpath_eval_bound parentZ parentW n j J s B hj hs (.inr k) hf
    have h2 := seed_Wpath_eval_bound parentZ parentW n j J s B hj hs _ he
    linarith

theorem seed_denominator_bound (parentZ parentW : ∀ k : ℕ, Fin 4 ⊕ Fin k)
    (n j J s B : ℕ) (hj : j ≤ J) (hs : s ≤ B) :
    ‖(PolynomialCurrentPath.commonDenominator (Zpath hardZ hardW parentZ parentW j)
      (Wpath hardZ hardW parentZ parentW j) n).eval (s : ℂ)‖ ≤ (2 : ℝ)^denominatorGuard n J B := by
  let C : ℝ := 2^coordinateGuard n J B
  have hC : 1 ≤ C := one_le_pow₀ (by norm_num)
  have ha : ∀ m ≤ n, ‖(PolynomialCurrentPath.commonDenominator (Zpath hardZ hardW parentZ parentW j)
      (Wpath hardZ hardW parentZ parentW j) m).eval (s : ℂ)‖ ≤ C^(2*m*(4+n)) := by
    intro m
    induction m with
    | zero => intro hm; simp [PolynomialCurrentPath.commonDenominator]
    | succ m ih =>
      intro hm
      rw [PolynomialCurrentPath.commonDenominator, eval_mul, norm_mul]
      have hd := CurrentDenominatorBounds.denominator_eval_bound
        (PolynomialCurrentPath.difference (Zpath hardZ hardW parentZ parentW j) m)
        (PolynomialCurrentPath.difference (Wpath hardZ hardW parentZ parentW j) m) s C (by positivity)
        (fun i => (seed_difference_bound parentZ parentW n j J s B hj hs m (by omega) i).1)
        (fun i => (seed_difference_bound parentZ parentW n j J s B hj hs m (by omega) i).2)
      apply (mul_le_mul hd (ih (by omega)) (norm_nonneg _) (by positivity)).trans
      rw [← pow_add]
      apply pow_le_pow_right₀ hC
      nlinarith
  simpa only [C, ← pow_mul, denominatorGuard] using ha n le_rfl

theorem seed_coordinate_height (parentZ parentW : ∀ k : ℕ, Fin 4 ⊕ Fin k)
    (n j J s B : ℕ) (hj : j ≤ J) (hs : s ≤ B) (i : Fin 4 ⊕ ℕ) (hi : labelHeight i ≤ n) :
    ∃ a b : ℤ,
      ((Zpath hardZ hardW parentZ parentW j i).eval (s : ℂ)).re = (a : ℝ)/2 ∧
      ((Zpath hardZ hardW parentZ parentW j i).eval (s : ℂ)).im = (b : ℝ)/2 ∧
      |a| ≤ (2 : ℤ)^coordinateGuard n J B ∧ |b| ≤ (2 : ℤ)^coordinateGuard n J B := by
  obtain ⟨a,b,ha,hb⟩ := seed_real_slice_rational parentZ parentW j s i
  have hz := seed_path_eval_bound parentZ parentW n j J s B hj hs i hi
  have hc : 2*((((n : ℝ)+1)*(1+(J : ℝ))^n)*(1+(B : ℝ))) ≤ (2 : ℝ)^coordinateGuard n J B := by
    exact_mod_cast (show 2*((n+1)*(1+J)^n*(1+B)) ≤ 2^coordinateGuard n J B by simpa [Nat.mul_assoc] using coordinate_dyadic n J B)
  refine ⟨a,b,ha,hb,?_,?_⟩
  · have hr := Complex.abs_re_le_norm ((Zpath hardZ hardW parentZ parentW j i).eval (s : ℂ))
    rw [ha, abs_div] at hr
    norm_num at hr
    have hh : |(a : ℝ)| ≤ (2 : ℝ)^coordinateGuard n J B := by linarith
    exact_mod_cast hh
  · have hr := Complex.abs_im_le_norm ((Zpath hardZ hardW parentZ parentW j i).eval (s : ℂ))
    rw [hb, abs_div] at hr
    norm_num at hr
    have hh : |(b : ℝ)| ≤ (2 : ℝ)^coordinateGuard n J B := by linarith
    exact_mod_cast hh

#print axioms seed_denominator_bound
#print axioms seed_coordinate_height
end Color.RealSliceBounds
