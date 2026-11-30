import GluonHardness.MultiSoftRecoil
import Mathlib.Algebra.Polynomial.BigOperators

/-! Explicit cleared-denominator polynomials for the actual hierarchical recoil,
on the equal-ratio diagonal. Degree estimates are uniform over all channels. -/
noncomputable section
namespace Color.MultiSoftPolynomial
open FourGluonSeed TreeAmplitudeModel TreePartitions MultiSoftRecoil Polynomial

abbrev Poly4 := Fin 4 → ℝ[X]

def polyDot (P Q : Poly4) : ℝ[X] := P 0*Q 0-P 1*Q 1-P 2*Q 2-P 3*Q 3

def outgoingPoly {m : ℕ} (q : Fin m → R4) (μ : Fin 4) : ℝ[X] :=
  C (base μ)+∑ i, C (q i μ)*Polynomial.X^(i.val+1)

def recoilPoly {m : ℕ} (q : Fin m → R4) : ℝ[X] :=
  C 2*polyDot (outgoingPoly q) (fun μ => C (ell μ))

def firstNumerator {m : ℕ} (q : Fin m → R4) (μ : Fin 4) : ℝ[X] :=
  polyDot (outgoingPoly q) (outgoingPoly q)*C (ell μ)

def secondNumerator {m : ℕ} (q : Fin m → R4) (μ : Fin 4) : ℝ[X] :=
  outgoingPoly q μ*recoilPoly q-firstNumerator q μ

def momentumNumerator {m : ℕ} (q : Fin m → R4) : (Fin 4 ⊕ Fin m) → Poly4
  | .inl i, μ => if i=0 then -firstNumerator q μ else
      if i=1 then -secondNumerator q μ else recoilPoly q*C (momentum i μ)
  | .inr i, μ => recoilPoly q*C (q i μ)*Polynomial.X^(i.val+1)

def channelNumerator {m : ℕ} (q : Fin m → R4) (A : Finset (Fin 4 ⊕ Fin m)) : ℝ[X] :=
  polyDot (fun μ => ∑ i ∈ A, momentumNumerator q i μ)
    (fun μ => ∑ i ∈ A, momentumNumerator q i μ)

def diagonalEnergy {m : ℕ} (t : ℝ) (i : Fin m) : ℝ := t^(i.val+1)

theorem diagonalEnergy_ratio {m : ℕ} (t : ℝ) :
    (diagonalEnergy t : Fin m → ℝ) = ratioEnergy (fun _ => t) := by
  funext i
  exact (ratioEnergy_diagonal t i).symm

theorem polyDot_eval (P Q : Poly4) (t : ℝ) :
    (polyDot P Q).eval t = dot (fun μ => (P μ).eval t) (fun μ => (Q μ).eval t) := by
  simp only [polyDot,dot,eval_sub,eval_mul]

theorem outgoingPoly_eval {m : ℕ} (q : Fin m → R4) (t : ℝ) (μ : Fin 4) :
    (outgoingPoly q μ).eval t = totalOutgoing q (diagonalEnergy t) μ := by
  simp only [outgoingPoly,totalOutgoing,diagonalEnergy,eval_add,eval_C,eval_finsetSum,
    eval_mul,eval_pow,eval_X,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem recoilPoly_eval {m : ℕ} (q : Fin m → R4) (t : ℝ) :
    (recoilPoly q).eval t = 2*dot (totalOutgoing q (diagonalEnergy t)) ell := by
  simp only [recoilPoly,eval_mul,eval_C,polyDot_eval,outgoingPoly_eval]

theorem firstNumerator_eval {m : ℕ} (q : Fin m → R4) (t : ℝ) (μ : Fin 4) :
    (firstNumerator q μ).eval t =
      dot (totalOutgoing q (diagonalEnergy t)) (totalOutgoing q (diagonalEnergy t))*ell μ := by
  simp only [firstNumerator,eval_mul,eval_C,polyDot_eval,outgoingPoly_eval]

theorem momentumNumerator_eval {m : ℕ} (q : Fin m → R4) (t : ℝ)
    (hR : dot (totalOutgoing q (diagonalEnergy t)) ell ≠ 0)
    (i : Fin 4 ⊕ Fin m) (μ : Fin 4) :
    (momentumNumerator q i μ).eval t =
      (recoilPoly q).eval t * momenta q (diagonalEnergy t) i μ := by
  cases i with
  | inl i =>
    by_cases h0 : i=0
    · simp only [momentumNumerator,momenta,h0,ite_true,eval_neg,firstNumerator_eval,
        recoilPoly_eval,incomingFirst,Pi.neg_apply,Pi.smul_apply,smul_eq_mul]
      field_simp
    · by_cases h1 : i=1
      · simp only [momentumNumerator,momenta,h1,show (1 : Fin 4) ≠ 0 by decide,if_false,ite_true,eval_neg,
          secondNumerator,eval_sub,eval_mul,outgoingPoly_eval,recoilPoly_eval,firstNumerator_eval,
          incomingSecond,incomingFirst,Pi.neg_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
        field_simp
      · simp only [momentumNumerator,momenta,h0,h1,if_false,eval_mul,eval_C]
  | inr i =>
    simp only [momentumNumerator,momenta,eval_mul,eval_pow,eval_X,eval_C,diagonalEnergy,
      Pi.smul_apply,smul_eq_mul]
    ring

/-- Every channel numerator is literal and evaluates to R² times its actual
Minkowski invariant; no common denominator over diagrams is introduced. -/
theorem channelNumerator_eval {m : ℕ} (q : Fin m → R4) (A : Finset (Fin 4 ⊕ Fin m))
    (t : ℝ) (hR : dot (totalOutgoing q (diagonalEnergy t)) ell ≠ 0) :
    (channelNumerator q A).eval t = (recoilPoly q).eval t ^ 2 *
      dot (∑ i ∈ A, momenta q (diagonalEnergy t) i) (∑ i ∈ A, momenta q (diagonalEnergy t) i) := by
  simp only [channelNumerator,polyDot_eval,eval_finsetSum,momentumNumerator_eval q t hR,
    ← Finset.mul_sum]
  have he : (fun μ => (recoilPoly q).eval t * ∑ i ∈ A, momenta q (diagonalEnergy t) i μ) =
      (recoilPoly q).eval t • ∑ i ∈ A, momenta q (diagonalEnergy t) i := by
    funext μ
    simp [Finset.sum_apply]
  rw [he,TreeSoftRecoil.dot_smul_left,dot_smul_right]
  ring

theorem degree_sub {P Q : ℝ[X]} {d : ℕ} (hP : P.natDegree ≤ d) (hQ : Q.natDegree ≤ d) :
    (P-Q).natDegree ≤ d := (natDegree_sub_le P Q).trans (max_le hP hQ)

theorem polyDot_degree (P Q : Poly4) (d e : ℕ)
    (hP : ∀ μ, (P μ).natDegree ≤ d) (hQ : ∀ μ, (Q μ).natDegree ≤ e) :
    (polyDot P Q).natDegree ≤ d+e := by
  exact degree_sub (degree_sub (degree_sub
    (natDegree_mul_le_of_le (hP 0) (hQ 0))
    (natDegree_mul_le_of_le (hP 1) (hQ 1)))
    (natDegree_mul_le_of_le (hP 2) (hQ 2)))
    (natDegree_mul_le_of_le (hP 3) (hQ 3))

theorem outgoingPoly_degree {m : ℕ} (q : Fin m → R4) (μ : Fin 4) :
    (outgoingPoly q μ).natDegree ≤ m := by
  apply natDegree_add_le_of_degree_le (by simp)
  apply natDegree_sum_le_of_forall_le
  intro i _
  have hi := natDegree_mul_le (p := C (q i μ)) (q := (Polynomial.X : ℝ[X])^(i.val+1))
  simp only [natDegree_C,natDegree_X_pow,zero_add] at hi
  exact hi.trans (by omega)

theorem recoilPoly_degree {m : ℕ} (q : Fin m → R4) : (recoilPoly q).natDegree ≤ m := by
  have hd := polyDot_degree (outgoingPoly q) (fun μ => C (ell μ)) m 0
    (outgoingPoly_degree q) (by intro μ; simp)
  have hm := natDegree_mul_le (p := C (2 : ℝ)) (q := polyDot (outgoingPoly q) (fun μ => C (ell μ)))
  simp only [natDegree_C,zero_add] at hm
  exact hm.trans (by simpa using hd)

theorem firstNumerator_degree {m : ℕ} (q : Fin m → R4) (μ : Fin 4) :
    (firstNumerator q μ).natDegree ≤ 2*m := by
  have hd := polyDot_degree (outgoingPoly q) (outgoingPoly q) m m
    (outgoingPoly_degree q) (outgoingPoly_degree q)
  have hm := natDegree_mul_le (p := polyDot (outgoingPoly q) (outgoingPoly q)) (q := C (ell μ))
  simp only [natDegree_C,add_zero] at hm
  exact hm.trans (by omega)

theorem secondNumerator_degree {m : ℕ} (q : Fin m → R4) (μ : Fin 4) :
    (secondNumerator q μ).natDegree ≤ 2*m := by
  apply degree_sub _ (firstNumerator_degree q μ)
  have hd := natDegree_mul_le_of_le (outgoingPoly_degree q μ) (recoilPoly_degree q)
  exact hd.trans (by omega)

theorem momentumNumerator_degree {m : ℕ} (q : Fin m → R4)
    (i : Fin 4 ⊕ Fin m) (μ : Fin 4) : (momentumNumerator q i μ).natDegree ≤ 2*m := by
  cases i with
  | inl i =>
    dsimp only [momentumNumerator]
    split_ifs
    · simpa using firstNumerator_degree q μ
    · simpa using secondNumerator_degree q μ
    · have hd := natDegree_mul_le (p := recoilPoly q) (q := C (momentum i μ))
      simp only [natDegree_C,add_zero] at hd
      exact hd.trans ((recoilPoly_degree q).trans (by omega))
  | inr i =>
    have h1 := natDegree_mul_le (p := recoilPoly q) (q := C (q i μ))
    simp only [natDegree_C,add_zero] at h1
    have h2 := natDegree_mul_le (p := recoilPoly q*C (q i μ)) (q := (Polynomial.X : ℝ[X])^(i.val+1))
    simp only [natDegree_X_pow] at h2
    have hr := recoilPoly_degree q
    exact h2.trans (by omega)

/-- The degree bound is uniform in the selected subset and requires no diagram enumeration. -/
theorem channelNumerator_degree {m : ℕ} (q : Fin m → R4) (A : Finset (Fin 4 ⊕ Fin m)) :
    (channelNumerator q A).natDegree ≤ 4*m := by
  have hd : ∀ μ, (∑ i ∈ A, momentumNumerator q i μ).natDegree ≤ 2*m := by
    intro μ
    exact natDegree_sum_le_of_forall_le A _ (fun i _ => momentumNumerator_degree q i μ)
  have hh := polyDot_degree _ _ (2*m) (2*m) hd hd
  exact hh.trans (by omega)

theorem diagonalEnergy_zero {m : ℕ} : (diagonalEnergy 0 : Fin m → ℝ)=0 := by
  funext i
  simp [diagonalEnergy]

theorem recoilPoly_zero {m : ℕ} (q : Fin m → R4) : (recoilPoly q).eval 0=4 := by
  rw [recoilPoly_eval,diagonalEnergy_zero]
  norm_num [totalOutgoing,base,ell,dot,Matrix.cons_val_two,Matrix.cons_val_three]

#print axioms recoilPoly_zero
#print axioms momentumNumerator_eval
#print axioms channelNumerator_eval
#print axioms channelNumerator_degree
end Color.MultiSoftPolynomial
