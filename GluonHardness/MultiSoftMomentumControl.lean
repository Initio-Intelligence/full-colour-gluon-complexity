import GluonHardness.MultiSoftFactorControl
import GluonHardness.MultiSoftJointMomentum

/-! Controls for the actual hard subset sums and divided pure-soft momenta. -/
noncomputable section
namespace Color.MultiSoftMomentumControl
open FourGluonSeed Polynomial MultiSoftCoefficientBound MultiSoftFactorControl
open MultiSoftJointChannels PolynomialFactorControl NormalizedTreeBounds

theorem vector_sum_control {ι : Type*} (s : Finset ι) (F : ι → ℝ → R4)
    (t K η : ℝ) (hF : ∀ i ∈ s, VectorControl (F i) t K η) :
    VectorControl (fun x => ∑ i ∈ s, F i x) t (s.card*K) η := by
  refine ⟨?_,?_,?_⟩ <;> intro μ
  · simp only [Finset.sum_apply]
    calc
      _ ≤ ∑ i ∈ s, |F i t μ| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ s, K := Finset.sum_le_sum (fun i hi => (hF i hi).value μ)
      _ = s.card*K := by simp
  · simp only [Finset.sum_apply]
    calc
      _ ≤ ∑ i ∈ s, |F i 0 μ| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ s, K := Finset.sum_le_sum (fun i hi => (hF i hi).origin μ)
      _ = s.card*K := by simp
  · simp only [Pi.sub_apply,Finset.sum_apply,← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ i ∈ s, |F i t μ-F i 0 μ| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ s, K*η := Finset.sum_le_sum (fun i hi => (hF i hi).difference μ)
      _ = s.card*K*η := by simp [mul_assoc]

theorem vector_mono {F : ℝ → R4} {t A B η : ℝ} (hF : VectorControl F t A η)
    (hAB : A ≤ B) (hη : 0 ≤ η) : VectorControl F t B η :=
  ⟨fun μ => (hF.value μ).trans hAB,fun μ => (hF.origin μ).trans hAB,
    fun μ => (hF.difference μ).trans (mul_le_mul_of_nonneg_right hAB hη)⟩

theorem actual_subset_control {m : ℕ} (q : Fin m → R4) (A : ℝ) (hA : 0 ≤ A)
    (hq : ∀ i μ, |q i μ| ≤ A) (S : Finset (Fin (4+m)))
    (t : ℝ) (ht : |t| ≤ 1) (hs : recoilScale m A*|t| ≤ 2) :
    VectorControl (fun x => ∑ i ∈ S, MultiSoftJointMomentum.actualMomenta q (fun _ => x) i)
      t (S.card*momentumScale m A) |t| := by
  apply vector_sum_control
  intro i _
  simpa only [MultiSoftJointMomentum.actualMomenta,MultiSoftRecoil.fullMomenta,
    Function.comp_apply,← MultiSoftPolynomial.diagonalEnergy_ratio] using
      momentum_control q A hA hq t ht hs (finSumFinEquiv.symm i)

def tailPoly {m : ℕ} (q : Fin m → R4) (I : Finset (Fin m)) (a : Fin m) (μ : Fin 4) : ℝ[X] :=
  ∑ i ∈ I, C (q i μ)*Polynomial.X^((Finset.Ioc a i).card)

theorem tailPoly_eval {m : ℕ} (q : Fin m → R4) (I : Finset (Fin m)) (a : Fin m)
    (μ : Fin 4) (t : ℝ) : (tailPoly q I a μ).eval t=softTail q I a (fun _ => t) μ := by
  simp only [tailPoly,softTail,tailEnergy,Finset.prod_const,Finset.sum_apply,
    eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,Pi.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem tailPoly_degree {m : ℕ} (q : Fin m → R4) (I : Finset (Fin m)) (a : Fin m) (μ : Fin 4) :
    (tailPoly q I a μ).natDegree ≤ m := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  have hh := natDegree_mul_le (p := C (q i μ)) (q := (Polynomial.X : ℝ[X])^((Finset.Ioc a i).card))
  simp only [natDegree_C,natDegree_X_pow,zero_add] at hh
  exact hh.trans (by simpa using (Finset.card_le_univ (s := Finset.Ioc a i)))

theorem tailPoly_bound {m : ℕ} (q : Fin m → R4) (A : ℝ) (_hA : 0 ≤ A)
    (hq : ∀ i μ, |q i μ| ≤ A) (I : Finset (Fin m)) (a : Fin m) (μ : Fin 4) :
    Bound (tailPoly q I a μ) (I.card*A) := by
  apply Bound.sum
  intro i _
  exact ((bound_C (q i μ)).mono (hq i μ)).mul_X_pow _

theorem softTail_control {m : ℕ} (q : Fin m → R4) (A : ℝ) (hA : 0 ≤ A)
    (hq : ∀ i μ, |q i μ| ≤ A) (I : Finset (Fin m)) (a : Fin m)
    (t : ℝ) (ht : |t| ≤ 1) :
    VectorControl (fun x => softTail q I a (fun _ => x)) t ((m+1)*(I.card*A)) |t| := by
  have hc (μ : Fin 4) := polynomial_control (tailPoly q I a μ) m (I.card*A)
    (tailPoly_degree q I a μ) (by positivity) (tailPoly_bound q A hA hq I a μ) t ht
  refine ⟨?_,?_,?_⟩ <;> intro μ
  · simpa only [tailPoly_eval] using (hc μ).value
  · simpa only [tailPoly_eval] using (hc μ).origin
  · simpa only [tailPoly_eval,Pi.sub_apply] using (hc μ).difference

#print axioms actual_subset_control
#print axioms softTail_control
end Color.MultiSoftMomentumControl
