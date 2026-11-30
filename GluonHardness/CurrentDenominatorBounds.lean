import GluonHardness.CurrentGaussianBounds

/-! Explicit magnitude bounds for actual angular denominators at bounded nodes. -/
noncomputable section
namespace Color.CurrentDenominatorBounds
open Polynomial AngularHierarchy CurrentDenominator CurrentPolynomialEvolution
open CurrentSelectedDenominator SeedAngularCurrent CurrentGaussianBounds
open scoped BigOperators

def coordinateBound (k : ℕ) (u : ℂ) : ℝ := ((k : ℝ)+1)*(1+‖u‖)^k

theorem coordinateBound_one_le (k : ℕ) (u : ℂ) : 1 ≤ coordinateBound k u := by
  have hp : (1 : ℝ) ≤ (1+‖u‖)^k := one_le_pow₀ (by linarith [norm_nonneg u])
  unfold coordinateBound
  nlinarith [Nat.cast_nonneg (α := ℝ) k]

theorem coordinateBound_mono (u : ℂ) {j k : ℕ} (h : j ≤ k) :
    coordinateBound j u ≤ coordinateBound k u := by
  unfold coordinateBound
  apply mul_le_mul
  · exact_mod_cast (Nat.add_le_add_right h 1)
  · exact pow_le_pow_right₀ (by linarith [norm_nonneg u]) h
  · positivity
  · positivity

set_option maxHeartbeats 1000000 in
theorem softCoordinate_eval_bound {H : Type*} (hard : H → ℂ)
    (parent : ∀ k : ℕ, H ⊕ Fin k) (hh : ∀ i, ‖hard i‖ ≤ 1) (k : ℕ) (u : ℂ) :
    ‖(softCoordinate hard parent k).eval u‖ ≤ coordinateBound (k+1) u := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rw [softCoordinate, eval_add, eval_pow, eval_X]
    have hprev : ‖(match parent k with
        | Sum.inl i => C (hard i)
        | Sum.inr j => softCoordinate hard parent j.val).eval u‖ ≤ coordinateBound k u := by
      split
      · simpa using (hh _).trans (coordinateBound_one_le k u)
      · rename_i j hj
        exact (ih j.val j.isLt).trans (coordinateBound_mono u (by omega))
    have hpow : ‖u‖^(k+1) ≤ (1+‖u‖)^(k+1) := by gcongr; linarith [norm_nonneg u]
    have hstep : (1+‖u‖)^k ≤ (1+‖u‖)^(k+1) :=
      pow_le_pow_right₀ (by linarith [norm_nonneg u]) (Nat.le_succ k)
    apply (norm_add_le _ _).trans
    rw [norm_pow]
    apply (add_le_add hprev hpow).trans
    calc
      coordinateBound k u + (1+‖u‖)^(k+1) ≤
          (((k : ℝ)+1)*(1+‖u‖)^(k+1)) + (1+‖u‖)^(k+1) := by
        unfold coordinateBound
        exact add_le_add (mul_le_mul_of_nonneg_left hstep (show (0:ℝ) ≤ (k:ℝ)+1 by positivity)) le_rfl
      _ = coordinateBound (k+1) u := by simp only [coordinateBound, Nat.cast_add, Nat.cast_one]; ring

theorem earlierCoordinate_eval_bound {h k : ℕ} (hard : Fin h → ℂ)
    (parent : ∀ k : ℕ, Fin h ⊕ Fin k) (hh : ∀ i, ‖hard i‖ ≤ 1)
    (i : Fin h ⊕ Fin k) (u : ℂ) :
    ‖(earlierCoordinate hard parent i).eval u‖ ≤ coordinateBound k u := by
  cases i with
  | inl i => simpa [earlierCoordinate] using (hh i).trans (coordinateBound_one_le k u)
  | inr j =>
      exact (softCoordinate_eval_bound hard parent hh j.val u).trans
        (coordinateBound_mono u (by omega))

theorem difference_eval_bound {h : ℕ} (hard : Fin h → ℂ)
    (parent : ∀ k : ℕ, Fin h ⊕ Fin k) (hh : ∀ i, ‖hard i‖ ≤ 1)
    (N k : ℕ) (hk : k < N) (i : Fin (h+k)) (u : ℂ) :
    ‖(difference hard parent k i).eval u‖ ≤ 2*coordinateBound N u := by
  rw [difference, eval_sub]
  have hs := (softCoordinate_eval_bound hard parent hh k u).trans
    (coordinateBound_mono u (by omega : k+1 ≤ N))
  have he := (earlierCoordinate_eval_bound hard parent hh (finSumFinEquiv.symm i) u).trans
    (coordinateBound_mono u (by omega : k ≤ N))
  exact (norm_sub_le _ _).trans (by linarith)

theorem denominator_eval_bound {r : ℕ} (Z W : Fin r → ℂ[X]) (u : ℂ) (C : ℝ)
    (hC : 0 ≤ C) (hZ : ∀ i, ‖(Z i).eval u‖ ≤ C) (hW : ∀ i, ‖(W i).eval u‖ ≤ C) :
    ‖(denominator Z W).eval u‖ ≤ C^(2*r) := by
  have hz : (∏ i, ‖(Z i).eval u‖) ≤ C^r := by
    simpa using Finset.prod_le_prod₀ (fun i (_ : i ∈ Finset.univ) => norm_nonneg ((Z i).eval u))
      (fun i _ => hZ i)
  have hw : (∏ i, ‖(W i).eval u‖) ≤ C^r := by
    simpa using Finset.prod_le_prod₀ (fun i (_ : i ∈ Finset.univ) => norm_nonneg ((W i).eval u))
      (fun i _ => hW i)
  simp only [denominator, eval_mul, eval_prod, norm_mul, norm_prod]
  calc
    _ ≤ C^r*C^r := mul_le_mul hz hw (by positivity) (pow_nonneg hC _)
    _ = C^(2*r) := by rw [← pow_add]; congr 1; omega

theorem commonDenominator_eval_bound_aux {h : ℕ} (hardZ hardW : Fin h → ℂ)
    (parentZ parentW : ∀ k : ℕ, Fin h ⊕ Fin k)
    (hZ : ∀ i, ‖hardZ i‖ ≤ 1) (hW : ∀ i, ‖hardW i‖ ≤ 1) (N : ℕ) (u : ℂ) :
    ∀ n ≤ N, ‖(commonDenominator hardZ hardW parentZ parentW n).eval u‖ ≤
      (2*coordinateBound N u)^(2*n*(h+N)) := by
  have hC : 1 ≤ 2*coordinateBound N u := by linarith [coordinateBound_one_le N u]
  intro n
  induction n with
  | zero => intro hn; simp [commonDenominator]
  | succ n ih =>
    intro hn
    rw [commonDenominator, eval_mul, norm_mul]
    have hd := denominator_eval_bound (difference hardZ parentZ n)
      (difference hardW parentW n) u (2*coordinateBound N u) (by linarith)
      (fun i => difference_eval_bound hardZ parentZ hZ N n (by omega) i u)
      (fun i => difference_eval_bound hardW parentW hW N n (by omega) i u)
    calc
      _ ≤ (2*coordinateBound N u)^(2*(h+n)) * (2*coordinateBound N u)^(2*n*(h+N)) :=
        mul_le_mul hd (ih (by omega)) (norm_nonneg _) (by positivity)
      _ = (2*coordinateBound N u)^(2*(h+n)+2*n*(h+N)) := (pow_add _ _ _).symm
      _ ≤ (2*coordinateBound N u)^(2*(n+1)*(h+N)) := by
        apply pow_le_pow_right₀ hC
        nlinarith

theorem commonDenominator_eval_bound {h : ℕ} (hardZ hardW : Fin h → ℂ)
    (parentZ parentW : ∀ k : ℕ, Fin h ⊕ Fin k)
    (hZ : ∀ i, ‖hardZ i‖ ≤ 1) (hW : ∀ i, ‖hardW i‖ ≤ 1) (n : ℕ) (u : ℂ) :
    ‖(commonDenominator hardZ hardW parentZ parentW n).eval u‖ ≤
      (2*coordinateBound n u)^(2*n*(h+n)) :=
  commonDenominator_eval_bound_aux hardZ hardW parentZ parentW hZ hW n u n le_rfl

theorem seed_hardZ_norm (i : Fin 4) : ‖hardZ i‖ ≤ 1 := by
  fin_cases i <;> simp [hardZ]

theorem seed_hardW_norm (i : Fin 4) : ‖hardW i‖ ≤ 1 := by
  simpa [hardW] using seed_hardZ_norm i

theorem seed_commonDenominator_eval_upper_bound
    (parentZ parentW : ∀ k : ℕ, Fin 4 ⊕ Fin k) (n : ℕ) (u : ℂ) (M : ℝ)
    (_hM : 0 ≤ M) (hu : ‖u‖ ≤ M) :
    ‖(commonDenominator hardZ hardW parentZ parentW n).eval u‖ ≤
      (2*((n : ℝ)+1)*(1+M)^n)^(2*n*(4+n)) := by
  apply (commonDenominator_eval_bound hardZ hardW parentZ parentW
    seed_hardZ_norm seed_hardW_norm n u).trans
  unfold coordinateBound
  rw [← mul_assoc]
  gcongr

theorem seed_commonDenominator_integer_bound
    (parentZ parentW : ∀ k : ℕ, Fin 4 ⊕ Fin k) (n j B : ℕ) (hj : j ≤ B) :
    ‖(commonDenominator hardZ hardW parentZ parentW n).eval (j : ℂ)‖ ≤
      (2*((n : ℝ)+1)*(1+(B : ℝ))^n)^(2*n*(4+n)) := by
  apply seed_commonDenominator_eval_upper_bound parentZ parentW n (j : ℂ) (B : ℝ)
    (Nat.cast_nonneg B)
  simpa using (show (j : ℝ) ≤ (B : ℝ) by exact_mod_cast hj)

/-- A deliberately coarse polynomial bit budget, with integer node bound `B`. -/
def denominatorGuard (n B : ℕ) : ℕ := (n+2+n*(B+1))*(2*n*(4+n))

theorem denominator_bound_dyadic (n B : ℕ) :
    (2*(n+1)*(1+B)^n)^(2*n*(4+n)) ≤ (2 : ℕ)^(denominatorGuard n B) := by
  have hn : n+1 ≤ 2^(n+1) := (show n+1 < 2^(n+1) from Nat.lt_two_pow_self).le
  have hB : 1+B ≤ 2^(B+1) := by simpa [Nat.add_comm] using (show B+1 < 2^(B+1) from Nat.lt_two_pow_self).le
  have hb : 2*(n+1)*(1+B)^n ≤ (2 : ℕ)^(n+2+n*(B+1)) := by
    calc
      _ ≤ 2^1 * 2^(n+1) * (2^(B+1))^n := by gcongr; norm_num
      _ = _ := by rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
  calc
    _ ≤ ((2 : ℕ)^(n+2+n*(B+1)))^(2*n*(4+n)) := Nat.pow_le_pow_left hb _
    _ = _ := by rw [← pow_mul]; rfl

theorem seed_commonDenominator_dyadic_bound
    (parentZ parentW : ∀ k : ℕ, Fin 4 ⊕ Fin k) (n j B : ℕ) (hj : j ≤ B) :
    ‖(commonDenominator hardZ hardW parentZ parentW n).eval (j : ℂ)‖ ≤
      (2 : ℝ)^(denominatorGuard n B) := by
  apply (seed_commonDenominator_integer_bound parentZ parentW n j B hj).trans
  exact_mod_cast denominator_bound_dyadic n B

#print axioms denominator_bound_dyadic
#print axioms seed_commonDenominator_dyadic_bound
#print axioms softCoordinate_eval_bound
#print axioms commonDenominator_eval_bound
#print axioms seed_commonDenominator_eval_upper_bound
#print axioms seed_commonDenominator_integer_bound
end Color.CurrentDenominatorBounds
