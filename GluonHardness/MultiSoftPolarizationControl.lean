import GluonHardness.MultiSoftFactorControl

/-! Quantitative coordinate bounds for the actual recoil polarization family. -/
noncomputable section
namespace Color.MultiSoftPolarizationControl
open FourGluonSeed MultiSoftRecoil MultiSoftPolynomial MultiSoftCoefficientBound
open MultiSoftFactorControl PolynomialFactorControl NormalizedTreeBounds TreeVertexBounds
open TreeAmplitudeModel
open TreeSoftRecoil (dot_sub_left dot_smul_left)
attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three

def outgoingScale (m : ℕ) (A : ℝ) : ℝ := (m+1)*qBound m A
def transportScale (m : ℕ) (A : ℝ) : ℝ :=
  16*outgoingScale m A*inverseRecoilScale m A
def polarizationScale (m : ℕ) (A B : ℝ) : ℝ := 1+B+transportScale m A

theorem seed_bound (i : Fin 4) (a : Fin 2) : VectorBound (polarization i a) 1 := by
  intro μ
  fin_cases i <;> fin_cases a <;> fin_cases μ <;> norm_num [polarization]

theorem ell_bound : VectorBound ell 1 := by
  intro μ
  fin_cases μ <;> norm_num [ell]

theorem outgoing_control {m : ℕ} (q : Fin m → R4) (A : ℝ)
    (hq : ∀ i μ, |q i μ| ≤ A) (t : ℝ) (ht : |t| ≤ 1) :
    VectorControl (fun x => totalOutgoing q (diagonalEnergy x)) t (outgoingScale m A) |t| := by
  have h μ := polynomial_control (outgoingPoly q μ) m (qBound m A)
    (outgoingPoly_degree q μ) (outgoingPoly_bound q A hq μ).nonneg
    (outgoingPoly_bound q A hq μ) t ht
  refine ⟨?_,?_,?_⟩ <;> intro μ
  · simpa only [outgoingPoly_eval,outgoingScale] using (h μ).value
  · simpa only [outgoingPoly_eval,outgoingScale] using (h μ).origin
  · simpa only [outgoingPoly_eval,outgoingScale,Pi.sub_apply] using (h μ).difference

theorem dot_fixed_control {f : ℝ → R4} {t D η : ℝ} (hD : 0 ≤ D) (hη : 0 ≤ η)
    (hf : VectorControl f t D η) (B : R4) (hB : VectorBound B 1) :
    ScalarControl (fun x => dot (f x) B) t (4*D) η := by
  refine ⟨?_,?_,?_⟩
  · simpa using dot_bound hD hf.value hB
  · simpa using dot_bound hD hf.origin hB
  · simpa only [dot_sub_left,mul_one,mul_assoc] using
      dot_bound (mul_nonneg hD hη) hf.difference hB

theorem inverse_reference_control {m : ℕ} (q : Fin m → R4) (A : ℝ)
    (hq : ∀ i μ, |q i μ| ≤ A) (t : ℝ) (ht : |t| ≤ 1)
    (hs : recoilScale m A*|t| ≤ 2) :
    ScalarControl (fun x => (dot (totalOutgoing q (diagonalEnergy x)) ell)⁻¹)
      t (2*inverseRecoilScale m A) |t| := by
  have h := inverse_recoil_control q A hq t ht hs
  have he (x : ℝ) : (dot (totalOutgoing q (diagonalEnergy x)) ell)⁻¹ =
      2*((recoilPoly q).eval x)⁻¹ := by
    rw [recoilPoly_eval,mul_inv_rev]
    ring
  refine ⟨?_,?_,?_⟩
  · rw [he,abs_mul,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left h.value (by norm_num)
  · rw [he,abs_mul,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left h.origin (by norm_num)
  · rw [he t,he 0,← mul_sub,abs_mul,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left h.difference (by norm_num : (0 : ℝ) ≤ 2)

theorem transported_second_eq (Q : R4) (a : Fin 2) :
    transported (incomingSecond Q) (polarization 1 a) =
      polarization 1 a-(dot Q (polarization 1 a)/dot Q ell) • ell := by
  unfold transported
  rw [incomingSecond_reference]
  congr 2
  simp only [incomingSecond,incomingFirst,dot_sub_left,dot_smul_left,
    seed_reference_transverse 1 (Or.inr rfl) a,mul_zero,sub_zero]

theorem transport_ratio_control {m : ℕ} (q : Fin m → R4) (A : ℝ)
    (hq : ∀ i μ, |q i μ| ≤ A) (t : ℝ) (ht : |t| ≤ 1)
    (hs : recoilScale m A*|t| ≤ 2) (a : Fin 2) :
    ScalarControl (fun x => dot (totalOutgoing q (diagonalEnergy x)) (polarization 1 a) /
      dot (totalOutgoing q (diagonalEnergy x)) ell) t (transportScale m A) |t| := by
  have hv := outgoing_control q A hq t ht
  have hD : 0 ≤ outgoingScale m A := (abs_nonneg _).trans (hv.value 0)
  have hn := dot_fixed_control hD (abs_nonneg t) hv _ (seed_bound 1 a)
  have hr := inverse_reference_control q A hq t ht hs
  have hR : 0 ≤ 2*inverseRecoilScale m A := (abs_nonneg _).trans hr.value
  have hh := scalar_mul (by positivity : 0 ≤ 4*outgoingScale m A) hR (abs_nonneg t) hn hr
  convert hh using 1
  · simp only [div_eq_mul_inv]
  · unfold transportScale
    ring

theorem transported_control {f : ℝ → ℝ} {t K η : ℝ} (hK : 0 ≤ K) (hη : 0 ≤ η)
    (hf : ScalarControl f t K η) (B : R4) (hB : VectorBound B 1) :
    VectorControl (fun x => B-f x • ell) t (1+K) η := by
  have hval (x : ℝ) (hx : |f x| ≤ K) : VectorBound (B-f x • ell) (1+K) := by
    intro μ
    calc
      |(B-f x • ell) μ| ≤ |B μ|+|f x*ell μ| := by
        simpa using abs_sub_le (B μ) 0 (f x*ell μ)
      _ ≤ 1+K*1 := add_le_add (hB μ)
        (by rw [abs_mul]; exact mul_le_mul hx (ell_bound μ) (abs_nonneg _) hK)
      _ = 1+K := by ring
  refine ⟨hval t hf.value,hval 0 hf.origin,?_⟩
  intro μ
  have he : ((B-f t • ell)-(B-f 0 • ell)) μ = -(f t-f 0)*ell μ := by
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [he,abs_mul,abs_neg]
  calc
    _ ≤ (K*η)*1 := mul_le_mul hf.difference (ell_bound μ) (abs_nonneg _) (mul_nonneg hK hη)
    _ ≤ (1+K)*η := by nlinarith

theorem vector_mono {f : ℝ → R4} {t K L η : ℝ}
    (hf : VectorControl f t K η) (hKL : K ≤ L) (hη : 0 ≤ η) :
    VectorControl f t L η :=
  ⟨fun μ => (hf.value μ).trans hKL,fun μ => (hf.origin μ).trans hKL,
    fun μ => (hf.difference μ).trans (mul_le_mul_of_nonneg_right hKL hη)⟩

theorem constant_control (B : R4) (L : ℝ) (hL : 0 ≤ L) (hB : VectorBound B L)
    (t : ℝ) : VectorControl (fun _ => B) t L |t| := by
  refine ⟨hB,hB,?_⟩
  intro μ
  simp only [Pi.sub_apply,sub_self,abs_zero]
  positivity

theorem polarization_control {m : ℕ} (q : Fin m → R4) (E : Fin m → Fin 2 → R4)
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hq : ∀ i μ, |q i μ| ≤ A) (hE : ∀ i a μ, |E i a μ| ≤ B)
    (t : ℝ) (ht : |t| ≤ 1) (hs : recoilScale m A*|t| ≤ 2)
    (i : Fin 4 ⊕ Fin m) (a : Fin 2) :
    VectorControl (fun x => polarizations q E (diagonalEnergy x) i a)
      t (polarizationScale m A B) |t| := by
  have hT : 0 ≤ transportScale m A := by
    unfold transportScale outgoingScale inverseRecoilScale recoilScale rBound qBound
    positivity
  cases i with
  | inl i =>
    by_cases hi : i=1
    · subst i
      have hr := transport_ratio_control q A hq t ht hs a
      have hh := transported_control hT (abs_nonneg t) hr _ (seed_bound 1 a)
      have he : (fun x => polarizations q E (diagonalEnergy x) (.inl 1) a)=
          (fun x => polarization 1 a-(dot (totalOutgoing q (diagonalEnergy x)) (polarization 1 a)/
            dot (totalOutgoing q (diagonalEnergy x)) ell) • ell) := by
        funext x
        simp only [polarizations,ite_true,transported_second_eq]
      rw [he]
      exact vector_mono hh (by unfold polarizationScale; linarith) (abs_nonneg t)
    · simp only [polarizations,hi,ite_false]
      exact vector_mono (constant_control _ 1 (by norm_num) (seed_bound i a) t)
        (by unfold polarizationScale; linarith) (abs_nonneg t)
  | inr i =>
    exact vector_mono (constant_control _ B hB (hE i a) t)
      (by unfold polarizationScale; linarith) (abs_nonneg t)

theorem full_polarization_control {m : ℕ} (q : Fin m → R4) (E : Fin m → Fin 2 → R4)
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hq : ∀ i μ, |q i μ| ≤ A) (hE : ∀ i a μ, |E i a μ| ≤ B)
    (t : ℝ) (ht : |t| ≤ 1) (hs : recoilScale m A*|t| ≤ 2)
    (i : Fin (4+m)) (a : Fin 2) :
    VectorControl (fun x => fullPolarizations q E (diagonalEnergy x) i a)
      t (polarizationScale m A B) |t| :=
  polarization_control q E A B hA hB hq hE t ht hs (finSumFinEquiv.symm i) a

#print axioms outgoing_control
#print axioms transport_ratio_control
#print axioms polarization_control
#print axioms full_polarization_control
end Color.MultiSoftPolarizationControl
