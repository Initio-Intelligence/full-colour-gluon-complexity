import GluonHardness.MultiSoftPolynomial

/-! Integer lifts of the literal cleared channel polynomials. -/
noncomputable section
namespace Color.MultiSoftIntegralCoefficients
open Polynomial FourGluonSeed MultiSoftRecoil MultiSoftPolynomial
open scoped BigOperators

def Integral (P : ℝ[X]) : Prop := ∃ Q : ℤ[X], Q.map (Int.castRingHom ℝ) = P

theorem integral_C (z : ℤ) : Integral (C (z : ℝ)) := ⟨C z,by simp⟩
theorem integral_X : Integral (Polynomial.X : ℝ[X]) := ⟨Polynomial.X,by simp⟩
theorem integral_add {P Q : ℝ[X]} (hP : Integral P) (hQ : Integral Q) : Integral (P+Q) := by
  obtain ⟨P,rfl⟩ := hP
  obtain ⟨Q,rfl⟩ := hQ
  exact ⟨P+Q,by simp⟩
theorem integral_sub {P Q : ℝ[X]} (hP : Integral P) (hQ : Integral Q) : Integral (P-Q) := by
  obtain ⟨P,rfl⟩ := hP
  obtain ⟨Q,rfl⟩ := hQ
  exact ⟨P-Q,by simp⟩
theorem integral_mul {P Q : ℝ[X]} (hP : Integral P) (hQ : Integral Q) : Integral (P*Q) := by
  obtain ⟨P,rfl⟩ := hP
  obtain ⟨Q,rfl⟩ := hQ
  exact ⟨P*Q,by simp⟩
theorem integral_neg {P : ℝ[X]} (hP : Integral P) : Integral (-P) := by
  obtain ⟨P,rfl⟩ := hP
  exact ⟨-P,by simp⟩
theorem integral_pow {P : ℝ[X]} (hP : Integral P) (k : ℕ) : Integral (P^k) := by
  obtain ⟨P,rfl⟩ := hP
  exact ⟨P^k,by simp⟩
theorem integral_sum {ι : Type*} (s : Finset ι) (P : ι → ℝ[X])
    (hP : ∀ i ∈ s, Integral (P i)) : Integral (∑ i ∈ s, P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using integral_C 0
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact integral_add (hP i (Finset.mem_insert_self _ _))
      (ih (fun j hj => hP j (Finset.mem_insert_of_mem hj)))

theorem integral_polyDot (P Q : Poly4) (hP : ∀ μ, Integral (P μ))
    (hQ : ∀ μ, Integral (Q μ)) : Integral (polyDot P Q) :=
  integral_sub (integral_sub (integral_sub (integral_mul (hP 0) (hQ 0))
    (integral_mul (hP 1) (hQ 1))) (integral_mul (hP 2) (hQ 2)))
    (integral_mul (hP 3) (hQ 3))

theorem polyDot_scale (P Q : Poly4) (a b : ℝ[X]) :
    polyDot (fun μ => a*P μ) (fun μ => b*Q μ) = (a*b)*polyDot P Q := by
  unfold polyDot
  ring

theorem integral_base (μ : Fin 4) : Integral (C (base μ)) := by
  fin_cases μ <;> norm_num [base] <;> first | (simpa using integral_C 2) | (simpa using integral_C 0)
theorem integral_ell (μ : Fin 4) : Integral (C (ell μ)) := by
  fin_cases μ <;> norm_num [ell] <;> first | (simpa using integral_C 1) | (simpa using integral_C 0)
theorem integral_seed (i μ : Fin 4) : Integral (C (momentum i μ)) := by
  fin_cases i <;> fin_cases μ <;> norm_num [momentum] <;>
    first | (simpa using integral_C 1) | (simpa using integral_C 0) | (simpa using integral_C (-1))

theorem scaled_outgoing {m : ℕ} (q : Fin m → R4) (δ : ℤ)
    (hq : ∀ i μ, ∃ z : ℤ, (δ : ℝ)*q i μ = (z : ℝ)) (μ : Fin 4) :
    Integral (C (δ : ℝ)*outgoingPoly q μ) := by
  rw [outgoingPoly,mul_add,Finset.mul_sum]
  apply integral_add (integral_mul (integral_C δ) (integral_base μ))
  apply integral_sum
  intro i _
  obtain ⟨z,hz⟩ := hq i μ
  rw [← mul_assoc,← C_mul,hz]
  exact integral_mul (integral_C z) (integral_pow integral_X _)

theorem scaled_recoil {m : ℕ} (q : Fin m → R4) (δ : ℤ)
    (hq : ∀ i μ, ∃ z : ℤ, (δ : ℝ)*q i μ = (z : ℝ)) :
    Integral (C (δ : ℝ)*recoilPoly q) := by
  have h := integral_mul (integral_C 2)
    (integral_polyDot (fun μ => C (δ : ℝ)*outgoingPoly q μ)
      (fun μ => C (ell μ)) (scaled_outgoing q δ hq) integral_ell)
  have he := polyDot_scale (outgoingPoly q) (fun μ => C (ell μ)) (C (δ : ℝ)) 1
  simp only [one_mul,mul_one] at he
  rw [he] at h
  simpa only [one_mul,mul_one,recoilPoly,mul_left_comm,Int.cast_ofNat] using h

theorem scaled_first {m : ℕ} (q : Fin m → R4) (δ : ℤ)
    (hq : ∀ i μ, ∃ z : ℤ, (δ : ℝ)*q i μ = (z : ℝ)) (μ : Fin 4) :
    Integral (C (δ : ℝ)^2*firstNumerator q μ) := by
  have h := integral_mul (integral_polyDot _ _ (scaled_outgoing q δ hq) (scaled_outgoing q δ hq))
    (integral_ell μ)
  rw [polyDot_scale] at h
  simpa only [firstNumerator,pow_two,mul_assoc] using h

theorem scaled_second {m : ℕ} (q : Fin m → R4) (δ : ℤ)
    (hq : ∀ i μ, ∃ z : ℤ, (δ : ℝ)*q i μ = (z : ℝ)) (μ : Fin 4) :
    Integral (C (δ : ℝ)^2*secondNumerator q μ) := by
  have h := integral_sub (integral_mul (scaled_outgoing q δ hq μ) (scaled_recoil q δ hq))
    (scaled_first q δ hq μ)
  convert h using 1
  unfold secondNumerator
  ring

theorem scaled_momentum {m : ℕ} (q : Fin m → R4) (δ : ℤ)
    (hq : ∀ i μ, ∃ z : ℤ, (δ : ℝ)*q i μ = (z : ℝ))
    (i : Fin 4 ⊕ Fin m) (μ : Fin 4) :
    Integral (C (δ : ℝ)^2*momentumNumerator q i μ) := by
  cases i with
  | inl i =>
    dsimp only [momentumNumerator]
    split_ifs
    · simpa only [mul_neg] using integral_neg (scaled_first q δ hq μ)
    · simpa only [mul_neg] using integral_neg (scaled_second q δ hq μ)
    · have h := integral_mul (integral_mul (integral_C δ) (scaled_recoil q δ hq)) (integral_seed i μ)
      convert h using 1
      ring
  | inr i =>
    obtain ⟨z,hz⟩ := hq i μ
    have h := integral_mul (integral_mul (scaled_recoil q δ hq) (integral_C z))
      (integral_pow integral_X (i.val+1))
    rw [← hz,C_mul] at h
    convert h using 1
    dsimp only [momentumNumerator]
    ring

theorem scaled_channel {m : ℕ} (q : Fin m → R4) (δ : ℤ)
    (hq : ∀ i μ, ∃ z : ℤ, (δ : ℝ)*q i μ = (z : ℝ))
    (A : Finset (Fin 4 ⊕ Fin m)) : Integral (C (δ : ℝ)^4*channelNumerator q A) := by
  have h (μ) := integral_sum A (fun i => C (δ : ℝ)^2*momentumNumerator q i μ)
    (fun i _ => scaled_momentum q δ hq i μ)
  have hh := integral_polyDot _ _ h h
  simp only [← Finset.mul_sum] at hh
  rw [polyDot_scale] at hh
  convert hh using 1
  dsimp only [channelNumerator]
  ring

theorem integral_coeff {P : ℝ[X]} (hP : Integral P) (k : ℕ) :
    ∃ z : ℤ, P.coeff k = (z : ℝ) := by
  obtain ⟨Q,rfl⟩ := hP
  exact ⟨Q.coeff k,by simp⟩

theorem integral_coeff_lower {P : ℝ[X]} (hP : Integral P) (k : ℕ)
    (hk : P.coeff k ≠ 0) : 1 ≤ |P.coeff k| := by
  obtain ⟨z,hz⟩ := integral_coeff hP k
  have hn : z ≠ 0 := by intro he; simp [he] at hz; exact hk hz
  have hp : (1 : ℤ) ≤ |z| := by have hh := abs_pos.mpr hn; omega
  rw [hz]
  exact_mod_cast hp

theorem scaled_coeff_lower {P : ℝ[X]} (δ : ℤ) (hδ : 0 < δ)
    (hP : Integral (C (δ : ℝ)^4*P)) (k : ℕ) (hk : P.coeff k ≠ 0) :
    1/(δ : ℝ)^4 ≤ |P.coeff k| := by
  have hd : (0 : ℝ) < δ := by exact_mod_cast hδ
  have hp : (0 : ℝ) < (δ : ℝ)^4 := pow_pos hd _
  have he : (C (δ : ℝ)^4*P).coeff k = (δ : ℝ)^4*P.coeff k := by
    rw [← C_pow,coeff_C_mul]
  have hn : (C (δ : ℝ)^4*P).coeff k ≠ 0 := by
    rw [he]
    exact mul_ne_zero (ne_of_gt hp) hk
  have h := integral_coeff_lower hP k hn
  rw [he,abs_mul,abs_of_pos hp] at h
  apply (div_le_iff₀ hp).mpr
  simpa [mul_comm] using h

theorem channel_coeff_lower {m : ℕ} (q : Fin m → R4) (δ : ℤ) (hδ : 0 < δ)
    (hq : ∀ i μ, ∃ z : ℤ, (δ : ℝ)*q i μ = (z : ℝ))
    (A : Finset (Fin 4 ⊕ Fin m)) (k : ℕ) (hk : (channelNumerator q A).coeff k ≠ 0) :
    1/(δ : ℝ)^4 ≤ |(channelNumerator q A).coeff k| :=
  scaled_coeff_lower δ hδ (scaled_channel q δ hq A) k hk

theorem quarter_channel_coeff_lower {m : ℕ} (q : Fin m → R4)
    (hq : ∀ i μ, ∃ z : ℤ, (4 : ℝ)*q i μ = (z : ℝ))
    (A : Finset (Fin 4 ⊕ Fin m)) (k : ℕ) (hk : (channelNumerator q A).coeff k ≠ 0) :
    (1/256 : ℝ) ≤ |(channelNumerator q A).coeff k| := by
  convert channel_coeff_lower q 4 (by norm_num) hq A k hk using 1
  norm_num

#print axioms scaled_outgoing
#print axioms scaled_momentum
#print axioms scaled_channel
#print axioms channel_coeff_lower
#print axioms quarter_channel_coeff_lower
end Color.MultiSoftIntegralCoefficients
