import GluonHardness.MultiSoftAmplitudePrecision
import GluonHardness.RationalRecoilBridge

/-! Explicit bounded integer-fraction encodings for actual dyadic recoil momenta. -/
noncomputable section
namespace Color.MultiSoftRationalEncoding
open FourGluonSeed MultiSoftPolynomial MultiSoftRecoil Polynomial
open MultiSoftIntegralCoefficients MultiSoftCoefficientBound MultiSoftDyadicBounds
open MultiSoftControlDyadic MultiSoftFactorControl

theorem integral_dyadic_eval (P : ℝ[X]) (hP : Integral P) (d k : ℕ)
    (hd : P.natDegree ≤ d) :
    ∃ z : ℤ, (2 : ℝ)^(k*d)*P.eval ((1/2 : ℝ)^k)=(z : ℝ) := by
  obtain ⟨Q,hQ⟩ := hP
  let z : ℤ := ∑ i ∈ P.support, Q.coeff i*2^(k*(d-i))
  refine ⟨z,?_⟩
  rw [eval_eq_sum,Polynomial.sum,Finset.mul_sum]
  dsimp only [z]
  push_cast
  apply Finset.sum_congr rfl
  intro i hi
  have hiD : i ≤ d := (le_natDegree_of_mem_supp i hi).trans hd
  have hc : P.coeff i=(Q.coeff i : ℝ) := by rw [← hQ]; simp
  rw [hc]
  have hp : (2 : ℝ)^(k*d)*((1/2 : ℝ)^k)^i=(2 : ℝ)^(k*(d-i)) := by
    rw [← pow_mul,show k*d=k*(d-i)+k*i by rw [← mul_add,Nat.sub_add_cancel hiD],pow_add]
    rw [mul_assoc,← mul_pow]
    norm_num
  calc
    _ = (Q.coeff i : ℝ)*((2 : ℝ)^(k*d)*((1/2 : ℝ)^k)^i) := by ring
    _ = _ := by rw [hp]

def encodingHeight (m k g : ℕ) : ℕ := 2*m*k+13*m+6*g+47

theorem scaled_momentum_integral {m : ℕ} (q : Fin m → R4)
    (hq : ∀ i μ, ∃ z : ℤ, (4 : ℝ)*q i μ=(z : ℝ))
    (i : Fin 4 ⊕ Fin m) (μ : Fin 4) :
    Integral (C (16 : ℝ)*momentumNumerator q i μ) := by
  simpa only [Int.cast_ofNat,← C_pow,show (4 : ℝ)^2=16 by norm_num] using scaled_momentum q 4 hq i μ

theorem scaled_recoil_integral {m : ℕ} (q : Fin m → R4)
    (hq : ∀ i μ, ∃ z : ℤ, (4 : ℝ)*q i μ=(z : ℝ)) :
    Integral (C (16 : ℝ)*recoilPoly q) := by
  have h := integral_mul (integral_C 4) (scaled_recoil q 4 hq)
  simpa only [Int.cast_ofNat,← mul_assoc,← C_mul,show (4 : ℝ)*4=16 by norm_num] using h

theorem recoil_integer {m : ℕ} (q : Fin m → R4)
    (hq : ∀ i μ, ∃ z : ℤ, (4 : ℝ)*q i μ=(z : ℝ)) (k : ℕ) :
    ∃ z : ℤ, (16*(2 : ℝ)^(k*(2*m)))*(recoilPoly q).eval ((1/2 : ℝ)^k)=(z : ℝ) := by
  have hd : (C (16 : ℝ)*recoilPoly q).natDegree ≤ 2*m := by
    exact ((natDegree_C_mul_le _ _).trans (recoilPoly_degree q)).trans (by omega)
  obtain ⟨z,hz⟩ := integral_dyadic_eval _ (scaled_recoil_integral q hq) (2*m) k hd
  refine ⟨z,?_⟩
  simpa only [eval_mul,eval_C,mul_left_comm,mul_assoc] using hz

theorem momentum_integer {m : ℕ} (q : Fin m → R4)
    (hq : ∀ i μ, ∃ z : ℤ, (4 : ℝ)*q i μ=(z : ℝ)) (k : ℕ)
    (i : Fin 4 ⊕ Fin m) (μ : Fin 4) :
    ∃ z : ℤ, (16*(2 : ℝ)^(k*(2*m)))*(momentumNumerator q i μ).eval ((1/2 : ℝ)^k)=(z : ℝ) := by
  have hd : (C (16 : ℝ)*momentumNumerator q i μ).natDegree ≤ 2*m :=
    (natDegree_C_mul_le _ _).trans (momentumNumerator_degree q i μ)
  obtain ⟨z,hz⟩ := integral_dyadic_eval _ (scaled_momentum_integral q hq i μ) (2*m) k hd
  refine ⟨z,?_⟩
  simpa only [eval_mul,eval_C,mul_left_comm,mul_assoc] using hz

theorem cleared_eval_bound (m k g : ℕ) (P : ℝ[X]) (hP : P.natDegree ≤ 2*m)
    (hc : ∀ j, |P.coeff j| ≤ momentumBound m (2^g)) :
    |(16*(2 : ℝ)^(k*(2*m)))*P.eval ((1/2 : ℝ)^k)| ≤ (2 : ℝ)^encodingHeight m k g := by
  have hM : 0 ≤ momentumBound m (2^g) := by unfold momentumBound firstBound rBound qBound; positivity
  have ht : |(1/2 : ℝ)^k| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have hv := (PolynomialFactorControl.polynomial_control P (2*m) (momentumBound m (2^g))
    hP hM hc ((1/2 : ℝ)^k) ht).value
  have hvb := dyadic_mul (2*m+1) (11*m+6*g+42)
    (show ((2*m : ℕ)+1 : ℝ) ≤ 2^(2*m+1) by simpa using nat_dyadic (2*m+1))
    (momentum_dyadic m g) hM
  have hscale : (16*(2 : ℝ)^(k*(2*m))) ≤ (2 : ℝ)^(4+k*(2*m)) := by
    rw [pow_add]; norm_num
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 16*(2 : ℝ)^(k*(2*m)))]
  have hh := dyadic_mul (4+k*(2*m)) ((2*m+1)+(11*m+6*g+42)) hscale (hv.trans hvb) (abs_nonneg _)
  apply hh.trans
  apply pow_le_pow_right₀ (by norm_num)
  unfold encodingHeight
  nlinarith

theorem cleared_recoil_bound {m : ℕ} (q : Fin m → R4) (k g : ℕ)
    (hq : ∀ i μ, |q i μ| ≤ (2 : ℝ)^g) :
    |(16*(2 : ℝ)^(k*(2*m)))*(recoilPoly q).eval ((1/2 : ℝ)^k)| ≤
      (2 : ℝ)^encodingHeight m k g := by
  have ht : |(1/2 : ℝ)^k| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have hv := (recoil_control q (2^g) hq ((1/2 : ℝ)^k) ht).value
  have hscale : (16*(2 : ℝ)^(k*(2*m))) ≤ (2 : ℝ)^(4+k*(2*m)) := by
    rw [pow_add]; norm_num
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 16*(2 : ℝ)^(k*(2*m)))]
  have hh := dyadic_mul (4+k*(2*m)) (3*m+g+13) hscale (hv.trans (recoil_scale m g)) (abs_nonneg _)
  apply hh.trans
  apply pow_le_pow_right₀ (by norm_num)
  unfold encodingHeight
  nlinarith

/-- A common signed nonzero denominator encodes every actual coordinate.
    Both integer magnitudes have an explicit polynomial binary exponent. -/
theorem bounded_common_fraction {m : ℕ} (q : Fin m → R4) (k g : ℕ)
    (hq : ∀ i μ, |q i μ| ≤ (2 : ℝ)^g)
    (hqi : ∀ i μ, ∃ z : ℤ, (4 : ℝ)*q i μ=(z : ℝ))
    (hR : (recoilPoly q).eval ((1/2 : ℝ)^k) ≠ 0) :
    ∃ d : ℤ, d ≠ 0 ∧ |d| ≤ (2 : ℤ)^encodingHeight m k g ∧
      ∀ i μ, ∃ z : ℤ, |z| ≤ (2 : ℤ)^encodingHeight m k g ∧
        momenta q (diagonalEnergy ((1/2 : ℝ)^k)) i μ=(z : ℝ)/(d : ℝ) := by
  obtain ⟨d,hd⟩ := recoil_integer q hqi k
  have hd0 : (d : ℝ) ≠ 0 := by rw [← hd]; exact mul_ne_zero (by positivity) hR
  have hdB := cleared_recoil_bound q k g hq
  rw [hd] at hdB
  refine ⟨d,by exact_mod_cast hd0,by exact_mod_cast hdB,?_⟩
  intro i μ
  obtain ⟨z,hz⟩ := momentum_integer q hqi k i μ
  have hzB := cleared_eval_bound m k g (momentumNumerator q i μ)
    (momentumNumerator_degree q i μ) (momentumNumerator_bound q (2^g) (by positivity) hq i μ)
  rw [hz] at hzB
  refine ⟨z,by exact_mod_cast hzB,?_⟩
  have hdot : dot (totalOutgoing q (diagonalEnergy ((1/2 : ℝ)^k))) ell ≠ 0 := by
    rw [recoilPoly_eval] at hR
    exact (mul_ne_zero_iff.mp hR).2
  apply (eq_div_iff hd0).mpr
  rw [← hz,momentumNumerator_eval q _ hdot,← hd]
  ring

/-- Positive common denominator, with no reduction-to-lowest-terms requirement. -/
theorem bounded_positive_fraction {m : ℕ} (q : Fin m → R4) (k g : ℕ)
    (hq : ∀ i μ, |q i μ| ≤ (2 : ℝ)^g)
    (hqi : ∀ i μ, ∃ z : ℤ, (4 : ℝ)*q i μ=(z : ℝ))
    (hR : (recoilPoly q).eval ((1/2 : ℝ)^k) ≠ 0) :
    ∃ d : ℤ, 0 < d ∧ d ≤ (2 : ℤ)^encodingHeight m k g ∧
      ∀ i μ, ∃ z : ℤ, |z| ≤ (2 : ℤ)^encodingHeight m k g ∧
        momenta q (diagonalEnergy ((1/2 : ℝ)^k)) i μ=(z : ℝ)/(d : ℝ) := by
  obtain ⟨d,hd0,hdB,hh⟩ := bounded_common_fraction q k g hq hqi hR
  by_cases hd : 0 < d
  · exact ⟨d,hd,by simpa [abs_of_pos hd] using hdB,hh⟩
  · have hn : d < 0 := by omega
    refine ⟨-d,by omega,by simpa [abs_of_neg hn] using hdB,?_⟩
    intro i μ
    obtain ⟨z,hz,hp⟩ := hh i μ
    exact ⟨-z,by simpa using hz,by simpa using hp⟩

theorem incoming_signs {m : ℕ} (q : Fin m → R4) (A : ℝ) (hA : 0 ≤ A)
    (hq : ∀ i μ, |q i μ| ≤ A) (hfuture : ∀ i, 0 < q i 0)
    (t : ℝ) (ht0 : 0 < t) (ht : |t| ≤ 1)
    (hR : recoilScale m A*|t| ≤ 2) (hM : momentumScale m A*|t| ≤ 1/2) :
    (∀ i : Fin 4, (momenta q (diagonalEnergy t) (.inl i) 0 < 0 ↔ i=0 ∨ i=1)) ∧
    (∀ i : Fin 4, i≠0 → i≠1 → 0 < momenta q (diagonalEnergy t) (.inl i) 0) ∧
    (∀ i : Fin m, 0 < momenta q (diagonalEnergy t) (.inr i) 0) := by
  have hb (i : Fin 4) := (momentum_control q A hA hq t ht hR (.inl i)).difference 0
  simp only [diagonalEnergy_zero,seed_at_zero,Pi.sub_apply] at hb
  have hn (i : Fin 4) (hi : i=0 ∨ i=1) : momenta q (diagonalEnergy t) (.inl i) 0 < 0 := by
    have hh := (abs_le.mp ((hb i).trans hM)).2
    rcases hi with rfl | rfl <;> norm_num [momentum] at hh ⊢ <;> linarith
  have hp (i : Fin 4) (h0 : i≠0) (h1 : i≠1) : 0 < momenta q (diagonalEnergy t) (.inl i) 0 := by
    have hh := (abs_le.mp ((hb i).trans hM)).1
    fin_cases i
    · exact (h0 rfl).elim
    · exact (h1 rfl).elim
    · norm_num [momenta,momentum]
    · norm_num [momenta,momentum]
  refine ⟨fun i => ⟨fun hi => ?_,hn i⟩,hp,?_⟩
  · by_contra hh
    have hpos := hp i (fun h => hh (Or.inl h)) (fun h => hh (Or.inr h))
    linarith
  · intro i
    change 0 < t^(i.val+1)*q i 0
    exact mul_pos (pow_pos ht0 _) (hfuture i)

open MultiSoftAmplitudePrecision

theorem dyadic_signs {m : ℕ} (q : Fin m → R4) (g b L k : ℕ)
    (hq : ∀ i μ, |q i μ| ≤ (2 : ℝ)^g) (hfuture : ∀ i, 0 < q i 0)
    (hk : L+precisionGuard m g b ≤ k) :
    (∀ i : Fin 4, (momenta q (diagonalEnergy ((1/2 : ℝ)^k)) (.inl i) 0 < 0 ↔ i=0 ∨ i=1)) ∧
    (∀ i : Fin 4, i≠0 → i≠1 → 0 < momenta q (diagonalEnergy ((1/2 : ℝ)^k)) (.inl i) 0) ∧
    (∀ i : Fin m, 0 < momenta q (diagonalEnergy ((1/2 : ℝ)^k)) (.inr i) 0) := by
  have hr := radius_bounds m g b L k hk
  have ht : |(1/2 : ℝ)^k| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  apply incoming_signs q (2^g) (by positivity) hq hfuture ((1/2 : ℝ)^k) (by positivity) ht hr.1
  rw [abs_of_nonneg (by positivity)]
  have hh := dyadic_product_tail _ (16*m+7*g+58) 1 k (momentum_scale m g)
    (by unfold precisionGuard variationGuard at hk; omega)
  simpa using hh

theorem fullMomenta_encoding {m : ℕ} (q : Fin m → R4) (g b L k : ℕ)
    (hq : ∀ i μ, |q i μ| ≤ (2 : ℝ)^g)
    (hqi : ∀ i μ, ∃ z : ℤ, (4 : ℝ)*q i μ=(z : ℝ))
    (hk : L+precisionGuard m g b ≤ k) :
    ∃ d : ℤ, 0 < d ∧ d ≤ (2 : ℤ)^encodingHeight m k g ∧
      ∀ i : Fin (4+m), ∀ μ : Fin 4, ∃ z : ℤ, |z| ≤ (2 : ℤ)^encodingHeight m k g ∧
        fullMomenta q (diagonalEnergy ((1/2 : ℝ)^k)) i μ=(z : ℝ)/(d : ℝ) := by
  have hr := radius_bounds m g b L k hk
  have ht : |(1/2 : ℝ)^k| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have hn := MultiSoftQuantitativeTree.recoil_nonzero q (2^g) hq ((1/2 : ℝ)^k) ht hr.1
  obtain ⟨d,hd,hdB,hh⟩ := bounded_positive_fraction q k g hq hqi hn
  exact ⟨d,hd,hdB,fun i μ => hh (finSumFinEquiv.symm i) μ⟩

/-- The bounded fractions simultaneously represent the literal rational query vector. -/
theorem fullMomenta_rational {m : ℕ} (q : Fin m → R4) (g b L k : ℕ)
    (hq : ∀ i μ, |q i μ| ≤ (2 : ℝ)^g)
    (hqi : ∀ i μ, ∃ z : ℤ, (4 : ℝ)*q i μ=(z : ℝ))
    (hk : L+precisionGuard m g b ≤ k) :
    ∃ (d : ℤ) (z : Fin (4+m) → Fin 4 → ℤ),
      0 < d ∧ d ≤ (2 : ℤ)^encodingHeight m k g ∧
      (∀ i μ, |z i μ| ≤ (2 : ℤ)^encodingHeight m k g) ∧
      (∀ i, RationalRecoilBridge.realify (fun μ => (z i μ : ℚ)/(d : ℚ))=
        fullMomenta q (diagonalEnergy ((1/2 : ℝ)^k)) i) := by
  obtain ⟨d,hd,hdB,hh⟩ := fullMomenta_encoding q g b L k hq hqi hk
  choose z hzB hz using hh
  refine ⟨d,z,hd,hdB,hzB,?_⟩
  intro i
  funext μ
  simpa [RationalRecoilBridge.realify] using (hz i μ).symm

theorem fullMomenta_signs {m : ℕ} (q : Fin m → R4) (g b L k : ℕ)
    (hq : ∀ i μ, |q i μ| ≤ (2 : ℝ)^g) (hfuture : ∀ i, 0 < q i 0)
    (hk : L+precisionGuard m g b ≤ k) :
    (∀ i : Fin (4+m), fullMomenta q (diagonalEnergy ((1/2 : ℝ)^k)) i 0 < 0 ↔ i=0 ∨ i=1) ∧
    (∀ i : Fin (4+m), fullMomenta q (diagonalEnergy ((1/2 : ℝ)^k)) i 0 ≠ 0) := by
  have hh := dyadic_signs q g b L k hq hfuture hk
  constructor
  · intro i
    obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective i
    simp only [fullMomenta,Function.comp_apply,Equiv.symm_apply_apply]
    cases j with
    | inl a =>
      rw [hh.1 a]
      constructor
      · rintro (rfl | rfl)
        · left; apply Fin.ext; rfl
        · right; apply Fin.ext; change (1 : ℕ) = 1 % (4+m); rw [Nat.mod_eq_of_lt (by omega)]
      · rintro (h | h)
        · left
          apply Fin.ext
          have hv := congrArg Fin.val h
          simpa [finSumFinEquiv_apply_left] using hv
        · right
          apply Fin.ext
          have hv := congrArg Fin.val h
          change a.val = 1 % (4+m) at hv
          rw [Nat.mod_eq_of_lt (by omega)] at hv
          exact hv
    | inr a =>
      constructor
      · intro hn
        exact False.elim (lt_asymm (hh.2.2 a) hn)
      · rintro (h | h)
        · have hv := congrArg Fin.val h
          change 4+a.val=0 at hv
          omega
        · have hv := congrArg Fin.val h
          change 4+a.val=1 % (4+m) at hv
          rw [Nat.mod_eq_of_lt (by omega)] at hv
          omega
  · intro i
    obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective i
    simp only [fullMomenta,Function.comp_apply,Equiv.symm_apply_apply]
    cases j with
    | inl a =>
      by_cases ha : a=0 ∨ a=1
      · exact ne_of_lt ((hh.1 a).mpr ha)
      · exact ne_of_gt (hh.2.1 a (fun h => ha (Or.inl h)) (fun h => ha (Or.inr h)))
    | inr a => exact ne_of_gt (hh.2.2 a)

#print axioms fullMomenta_signs
#print axioms dyadic_signs
#print axioms fullMomenta_encoding
#print axioms fullMomenta_rational
#print axioms bounded_positive_fraction
#print axioms incoming_signs
#print axioms integral_dyadic_eval
#print axioms recoil_integer
#print axioms momentum_integer
end Color.MultiSoftRationalEncoding
