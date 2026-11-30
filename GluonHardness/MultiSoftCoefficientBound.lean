import GluonHardness.MultiSoftPolynomial

/-! Explicit polynomial coefficient bounds for the actual recoil channels. -/
noncomputable section
namespace Color.MultiSoftCoefficientBound
open FourGluonSeed MultiSoftRecoil MultiSoftPolynomial Polynomial

def Bound (P : ℝ[X]) (B : ℝ) : Prop := ∀ k, |P.coeff k| ≤ B

theorem Bound.nonneg {P : ℝ[X]} {B : ℝ} (h : Bound P B) : 0 ≤ B :=
  (abs_nonneg _).trans (h 0)

theorem Bound.mono {P : ℝ[X]} {A B : ℝ} (h : Bound P A) (hAB : A ≤ B) : Bound P B :=
  fun i => (h i).trans hAB

theorem bound_C (a : ℝ) : Bound (C a) |a| := by
  intro i
  by_cases hi : i=0 <;> simp [coeff_C,hi]

theorem Bound.neg {P : ℝ[X]} {A : ℝ} (h : Bound P A) : Bound (-P) A := by
  intro i
  simpa only [coeff_neg,abs_neg] using h i

theorem Bound.add {P Q : ℝ[X]} {A B : ℝ} (hP : Bound P A) (hQ : Bound Q B) :
    Bound (P+Q) (A+B) := by
  intro i
  rw [coeff_add]
  exact (abs_add_le _ _).trans (add_le_add (hP i) (hQ i))

theorem Bound.sub {P Q : ℝ[X]} {A B : ℝ} (hP : Bound P A) (hQ : Bound Q B) :
    Bound (P-Q) (A+B) := by simpa [sub_eq_add_neg] using hP.add hQ.neg

theorem Bound.mul_C {P : ℝ[X]} {A B : ℝ} (hP : Bound P A) (b : ℝ) (hb : |b| ≤ B) :
    Bound (P*C b) (A*B) := by
  intro i
  rw [coeff_mul_C,abs_mul]
  exact mul_le_mul (hP i) hb (abs_nonneg _) hP.nonneg

theorem Bound.mul_X_pow {P : ℝ[X]} {A : ℝ} (hP : Bound P A) (n : ℕ) :
    Bound (P*Polynomial.X^n) A := by
  intro i
  rw [coeff_mul_X_pow']
  split_ifs
  · exact hP _
  · simpa using hP.nonneg

theorem Bound.sum {ι : Type*} (s : Finset ι) (P : ι → ℝ[X]) (A : ℝ)
    (hP : ∀ i ∈ s, Bound (P i) A) : Bound (∑ i ∈ s, P i) (s.card*A) := by
  intro k
  rw [finsetSum_coeff]
  calc
    _ ≤ ∑ i ∈ s, |(P i).coeff k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ s, A := Finset.sum_le_sum (fun i hi => hP i hi k)
    _ = s.card*A := by simp

/-- A coefficient of a product has at most d+1 nonzero convolution terms. -/
theorem Bound.mul {P Q : ℝ[X]} {A B : ℝ} (hP : Bound P A) (hQ : Bound Q B)
    (d : ℕ) (hd : (P*Q).natDegree ≤ d) : Bound (P*Q) ((d+1)*A*B) := by
  intro k
  by_cases hk : k ≤ d
  · rw [coeff_mul]
    calc
      _ ≤ ∑ x ∈ Finset.antidiagonal k, |P.coeff x.1*Q.coeff x.2| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x ∈ Finset.antidiagonal k, A*B := by
        apply Finset.sum_le_sum
        intro x _
        rw [abs_mul]
        exact mul_le_mul (hP _) (hQ _) (abs_nonneg _) hP.nonneg
      _ = (k+1)*(A*B) := by simp [Finset.Nat.card_antidiagonal,Nat.cast_add,Nat.cast_one]
      _ ≤ (d+1)*A*B := by
        have hh : (k : ℝ)+1 ≤ (d : ℝ)+1 := by exact_mod_cast Nat.add_le_add_right hk 1
        have hp := mul_le_mul_of_nonneg_right hh (mul_nonneg hP.nonneg hQ.nonneg)
        simpa [mul_assoc] using hp
  · rw [coeff_eq_zero_of_natDegree_lt (by omega),abs_zero]
    exact mul_nonneg (mul_nonneg (by positivity) hP.nonneg) hQ.nonneg

def qBound (m : ℕ) (A : ℝ) : ℝ := 2+m*A

def rBound (m : ℕ) (A : ℝ) : ℝ := 8*(m+1)*qBound m A

def firstBound (m : ℕ) (A : ℝ) : ℝ := 4*(2*m+1)*(qBound m A)^2

def momentumBound (m : ℕ) (A : ℝ) : ℝ :=
  firstBound m A+(2*m+1)*qBound m A*rBound m A+rBound m A*(A+1)

def channelBound (m : ℕ) (A : ℝ) : ℝ :=
  4*(4*m+1)*((m+4)*momentumBound m A)^2

theorem polyDot_bound (P Q : Poly4) (d e : ℕ) (A B : ℝ)
    (hP : ∀ μ, Bound (P μ) A) (hQ : ∀ μ, Bound (Q μ) B)
    (hd : ∀ μ, (P μ).natDegree ≤ d) (he : ∀ μ, (Q μ).natDegree ≤ e) :
    Bound (polyDot P Q) (4*(d+e+1)*A*B) := by
  have hp := fun μ => (hP μ).mul (hQ μ) (d+e) (natDegree_mul_le_of_le (hd μ) (he μ))
  have hh := ((hp 0).sub (hp 1)).sub (hp 2) |>.sub (hp 3)
  convert hh using 1
  · rfl
  · push_cast
    ring

theorem outgoingPoly_bound {m : ℕ} (q : Fin m → R4) (A : ℝ)
    (hq : ∀ i μ, |q i μ| ≤ A) (μ : Fin 4) : Bound (outgoingPoly q μ) (qBound m A) := by
  have hb : Bound (C (base μ)) 2 := (bound_C _).mono (by
    fin_cases μ <;> norm_num [base,Matrix.cons_val_two,Matrix.cons_val_three])
  have hs := Bound.sum Finset.univ (fun i => C (q i μ)*Polynomial.X^(i.val+1)) A
    (fun i _ => ((bound_C _).mono (hq i μ)).mul_X_pow _)
  simpa only [outgoingPoly,qBound,Finset.card_univ,Fintype.card_fin] using hb.add hs

theorem recoilPoly_bound {m : ℕ} (q : Fin m → R4) (A : ℝ)
    (hq : ∀ i μ, |q i μ| ≤ A) : Bound (recoilPoly q) (rBound m A) := by
  have he : ∀ μ, Bound (C (ell μ)) 1 := fun μ => (bound_C _).mono (by
    fin_cases μ <;> norm_num [ell,Matrix.cons_val_two,Matrix.cons_val_three])
  have hh := polyDot_bound (outgoingPoly q) (fun μ => C (ell μ)) m 0 (qBound m A) 1
    (outgoingPoly_bound q A hq) he (outgoingPoly_degree q) (by intro μ; simp)
  have h2 := hh.mul_C 2 (by norm_num : |(2 : ℝ)| ≤ 2)
  convert h2 using 1
  · simp only [recoilPoly,mul_comm]
  · simp only [rBound,Nat.cast_zero,add_zero]
    ring

theorem firstNumerator_bound {m : ℕ} (q : Fin m → R4) (A : ℝ)
    (hq : ∀ i μ, |q i μ| ≤ A) (μ : Fin 4) :
    Bound (firstNumerator q μ) (firstBound m A) := by
  have hh := polyDot_bound (outgoingPoly q) (outgoingPoly q) m m (qBound m A) (qBound m A)
    (outgoingPoly_bound q A hq) (outgoingPoly_bound q A hq) (outgoingPoly_degree q) (outgoingPoly_degree q)
  have hm := hh.mul_C (ell μ) (by fin_cases μ <;> norm_num [ell,Matrix.cons_val_two,Matrix.cons_val_three] : |ell μ| ≤ 1)
  convert hm using 1
  · rfl
  · simp only [firstBound]
    ring


theorem momentumNumerator_bound {m : ℕ} (q : Fin m → R4) (A : ℝ) (hA : 0 ≤ A)
    (hq : ∀ i μ, |q i μ| ≤ A) (i : Fin 4 ⊕ Fin m) (μ : Fin 4) :
    Bound (momentumNumerator q i μ) (momentumBound m A) := by
  have hqb : 0 ≤ qBound m A := by unfold qBound; positivity
  have hrb : 0 ≤ rBound m A := by unfold rBound; positivity
  have hfb : 0 ≤ firstBound m A := by unfold firstBound; positivity
  have hmb : 0 ≤ (2*(m : ℝ)+1)*qBound m A*rBound m A := by positivity
  cases i with
  | inl i =>
    dsimp only [momentumNumerator]
    split_ifs
    · exact (firstNumerator_bound q A hq μ).neg.mono (by unfold momentumBound; nlinarith)
    · have hm := (outgoingPoly_bound q A hq μ).mul (recoilPoly_bound q A hq) (2*m)
        (by have h := natDegree_mul_le_of_le (outgoingPoly_degree q μ) (recoilPoly_degree q); omega)
      have hh := (hm.sub (firstNumerator_bound q A hq μ)).neg
      apply hh.mono
      unfold momentumBound
      push_cast
      nlinarith
    · have hh := (recoilPoly_bound q A hq).mul_C (momentum i μ) (by
        fin_cases i <;> fin_cases μ <;> norm_num [momentum,Matrix.cons_val_two,Matrix.cons_val_three] : |momentum i μ| ≤ 1)
      exact hh.mono (by unfold momentumBound; nlinarith)
  | inr i =>
    have hh := ((recoilPoly_bound q A hq).mul_C (q i μ) (hq i μ)).mul_X_pow (i.val+1)
    exact hh.mono (by unfold momentumBound; nlinarith)

/-- A single polynomial-in-m bound controls every coefficient of every actual
channel numerator, without enumerating the selected subsets. -/
theorem channelNumerator_bound {m : ℕ} (q : Fin m → R4) (A : ℝ) (hA : 0 ≤ A)
    (hq : ∀ i μ, |q i μ| ≤ A) (S : Finset (Fin 4 ⊕ Fin m)) :
    Bound (channelNumerator q S) (channelBound m A) := by
  have hmb : 0 ≤ momentumBound m A := by
    unfold momentumBound firstBound rBound qBound
    positivity
  have hb : ∀ μ, Bound (∑ i ∈ S, momentumNumerator q i μ) ((m+4)*momentumBound m A) := by
    intro μ
    have hh := Bound.sum S (fun i => momentumNumerator q i μ) (momentumBound m A)
      (fun i _ => momentumNumerator_bound q A hA hq i μ)
    apply hh.mono
    apply mul_le_mul_of_nonneg_right _ hmb
    have hc := Finset.card_le_univ S
    simp only [Fintype.card_sum,Fintype.card_fin] at hc
    exact_mod_cast (show S.card ≤ m+4 by omega)
  have hd : ∀ μ, (∑ i ∈ S, momentumNumerator q i μ).natDegree ≤ 2*m := by
    intro μ
    exact natDegree_sum_le_of_forall_le S _ (fun i _ => momentumNumerator_degree q i μ)
  have hh := polyDot_bound _ _ (2*m) (2*m) ((m+4)*momentumBound m A)
    ((m+4)*momentumBound m A) hb hb hd hd
  convert hh using 1
  · rfl
  · unfold channelBound
    push_cast
    ring

#print axioms Bound.mul
#print axioms outgoingPoly_bound
#print axioms momentumNumerator_bound
#print axioms channelNumerator_bound
end Color.MultiSoftCoefficientBound
