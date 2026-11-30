import GluonHardness.TreeQuantitativeControl

/-! Finite diagram, root-contraction, and inclusive-square error estimates. -/
noncomputable section
namespace Color.NormalizedObservableBounds
open FourGluonSeed TreeAmplitudeModel NormalizedTreeBounds TreeVertexBounds

theorem expression_uniform (E : Expression) (t K η : ℝ) (W : ℕ)
    (hK : 1 ≤ K) (hη : 0 ≤ η) (hE : E.Controlled t K η) (hW : E.weight ≤ W) :
    CurrentBound (E.eval t) ((cap K)^W) ∧ CurrentBound (E.eval 0) ((cap K)^W) ∧
    CurrentBound (E.eval t-E.eval 0) ((W : ℝ)*(cap K)^W*η) := by
  have hh := expression_estimate E t K η (by linarith) hη hE
  have hcap : 1 ≤ cap K := by unfold cap; linarith
  have hp := pow_le_pow_right₀ hcap hW
  refine ⟨current_mono hh.1 hp,current_mono hh.2.1 hp,current_mono hh.2.2 ?_⟩
  apply mul_le_mul_of_nonneg_right _ hη
  exact mul_le_mul (by exact_mod_cast hW) hp (by positivity) (Nat.cast_nonneg W)

theorem current_sum_bound {ι : Type*} (s : Finset ι) (F : ι → Current) (B : ℝ)
    (hF : ∀ i ∈ s, CurrentBound (F i) B) : CurrentBound (∑ i ∈ s, F i) (s.card*B) := by
  intro a μ
  simp only [Finset.sum_apply]
  calc
    _ ≤ ∑ i ∈ s, |F i a μ| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ s, B := Finset.sum_le_sum (fun i hi => hF i hi a μ)
    _ = s.card*B := by simp

theorem expression_sum_bound {ι : Type*} (s : Finset ι) (E : ι → Expression)
    (t K η : ℝ) (W : ℕ) (hK : 1 ≤ K) (hη : 0 ≤ η)
    (hE : ∀ i ∈ s, (E i).Controlled t K η) (hW : ∀ i ∈ s, (E i).weight ≤ W) :
    CurrentBound (∑ i ∈ s, (E i).eval t) (s.card*(cap K)^W) ∧
    CurrentBound (∑ i ∈ s, (E i).eval 0) (s.card*(cap K)^W) ∧
    CurrentBound ((∑ i ∈ s, (E i).eval t)-(∑ i ∈ s, (E i).eval 0))
      (s.card*((W : ℝ)*(cap K)^W*η)) := by
  have hh i hi := expression_uniform (E i) t K η W hK hη (hE i hi) (hW i hi)
  refine ⟨current_sum_bound s _ _ (fun i hi => (hh i hi).1),
    current_sum_bound s _ _ (fun i hi => (hh i hi).2.1),?_⟩
  rw [← Finset.sum_sub_distrib]
  exact current_sum_bound s _ _ (fun i hi => (hh i hi).2.2)

theorem contraction_difference (e e₀ J J₀ : R4) (K B D η : ℝ)
    (hK : 0 ≤ K) (hB : 0 ≤ B) (hD : 0 ≤ D) (hη : 0 ≤ η)
    (he : VectorBound (e-e₀) (K*η)) (he₀ : VectorBound e₀ K)
    (hJ : VectorBound J B) (hJJ : VectorBound (J-J₀) D) :
    |dot e J-dot e₀ J₀| ≤ 4*(K*η)*B+4*K*D := by
  have hh : dot e J-dot e₀ J₀=dot (e-e₀) J+dot e₀ (J-J₀) := by unfold dot; simp only [Pi.sub_apply]; ring
  rw [hh]
  exact (abs_add_le _ _).trans (add_le_add
    (dot_bound (mul_nonneg hK hη) he hJ) (dot_bound hK he₀ hJJ))

theorem contraction_control (e : ℝ → R4) (J : ℝ → Current) (a : ColorIndex)
    (t K B η : ℝ) (W : ℕ) (hK : 0 ≤ K) (hB : 0 ≤ B) (hη : 0 ≤ η)
    (he : VectorControl e t K η) (hJ : CurrentBound (J t) B) (hJ₀ : CurrentBound (J 0) B)
    (hΔ : CurrentBound (J t-J 0) ((W : ℝ)*B*η)) :
    |dot (e t) (J t a)| ≤ 4*K*B ∧ |dot (e 0) (J 0 a)| ≤ 4*K*B ∧
    |dot (e t) (J t a)-dot (e 0) (J 0 a)| ≤ ((W : ℝ)+1)*(4*K*B)*η := by
  refine ⟨dot_bound hK he.value (hJ a),dot_bound hK he.origin (hJ₀ a),?_⟩
  have hh := contraction_difference (e t) (e 0) (J t a) (J 0 a) K B ((W : ℝ)*B*η) η
    hK hB (by positivity) hη he.difference he.origin (hJ a) (hΔ a)
  convert hh using 1
  ring

theorem square_difference (x y A D : ℝ) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hx : |x| ≤ A) (hy : |y| ≤ A) (hd : |x-y| ≤ D) : |x^2-y^2| ≤ 2*A*D := by
  rw [sq_sub_sq,abs_mul]
  have hs : |x+y| ≤ 2*A := (abs_add_le _ _).trans (by linarith)
  have hh := mul_le_mul hd hs (abs_nonneg _) hD
  nlinarith [hh]

theorem inclusive_square_error {ι : Type*} (s : Finset ι) (f g : ι → ℝ) (A D : ℝ)
    (hA : 0 ≤ A) (hD : 0 ≤ D) (hf : ∀ i ∈ s, |f i| ≤ A) (hg : ∀ i ∈ s, |g i| ≤ A)
    (hΔ : ∀ i ∈ s, |f i-g i| ≤ D) :
    |(∑ i ∈ s, (f i)^2)-(∑ i ∈ s, (g i)^2)| ≤ s.card*(2*A*D) := by
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ s, |(f i)^2-(g i)^2| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ s, 2*A*D := Finset.sum_le_sum (fun i hi =>
      square_difference _ _ _ _ hA hD (hf i hi) (hg i hi) (hΔ i hi))
    _ = s.card*(2*A*D) := by simp

#print axioms expression_sum_bound
#print axioms contraction_control
#print axioms inclusive_square_error
end Color.NormalizedObservableBounds
