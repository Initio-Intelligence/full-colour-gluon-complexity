import GluonHardness.NormalizedObservableBounds
import GluonHardness.TreeInclusiveObservable

/-! Exact full color/polarization observable from normalized real tree currents. -/
noncomputable section
namespace Color.NormalizedAmplitudeModel
open FourGluonSeed TreeAmplitudeModel TreeInclusiveObservable

def realAmplitude {n : ℕ} (p ε : Fin n → R4) (c : Fin n → ColorIndex) (r : Fin n) : ℝ :=
  dot (ε r) (amputatedCurrent p ε c (Finset.univ.erase r) (c r))

theorem normSq_amplitude {n : ℕ} (p ε : Fin n → R4) (c : Fin n → ColorIndex) (r : Fin n) :
    Complex.normSq (amplitude p ε c r)=(realAmplitude p ε c r)^2 := by
  simp only [amplitude,Complex.normSq_mul,Complex.normSq_neg,map_pow,Complex.normSq_I,
    one_pow,one_mul,Complex.normSq_ofReal,realAmplitude,pow_two]

def normalizedRealAmplitude {n : ℕ} (p ε : Fin n → R4) (c : Fin n → ColorIndex)
    (r : Fin n) (s : ℝ) : ℝ :=
  dot (ε r) ((s • amputatedCurrent p ε c (Finset.univ.erase r)) (c r))

theorem normalizedRealAmplitude_eq {n : ℕ} (p ε : Fin n → R4) (c : Fin n → ColorIndex)
    (r : Fin n) (s : ℝ) : normalizedRealAmplitude p ε c r s=s*realAmplitude p ε c r := by
  simp only [normalizedRealAmplitude,realAmplitude,Pi.smul_apply,dot_smul_right]

theorem normalized_squaredNorm {n : ℕ} (p : Fin n → R4) (ε : Fin n → Fin 2 → R4)
    (r : Fin n) (s : ℝ) :
    s^2*squaredNorm p ε r=∑ h : Fin n → Fin 2, ∑ c : Fin n → ColorIndex,
      (normalizedRealAmplitude p (fun i => ε i (h i)) c r s)^2 := by
  simp only [squaredNorm,Finset.mul_sum,normSq_amplitude,normalizedRealAmplitude_eq,mul_pow]

theorem all_assignment_count (n : ℕ) :
    Fintype.card ((Fin n → Fin 2) × (Fin n → ColorIndex))=16^n := by
  simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,ColorIndex,← mul_pow]
  norm_num

theorem normalized_squaredNorm_error {n : ℕ} (p : Fin n → R4) (ε : Fin n → Fin 2 → R4)
    (r : Fin n) (s : ℝ) (G : (Fin n → Fin 2) → (Fin n → ColorIndex) → ℝ)
    (A D : ℝ) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hF : ∀ (h : Fin n → Fin 2) c, |normalizedRealAmplitude p (fun i => ε i (h i)) c r s| ≤ A)
    (hG : ∀ h c, |G h c| ≤ A)
    (hΔ : ∀ h c, |normalizedRealAmplitude p (fun i => ε i (h i)) c r s-G h c| ≤ D) :
    |s^2*squaredNorm p ε r-(∑ h, ∑ c, (G h c)^2)| ≤ (16 : ℝ)^n*(2*A*D) := by
  rw [normalized_squaredNorm]
  have hh := NormalizedObservableBounds.inclusive_square_error
    (Finset.univ : Finset ((Fin n → Fin 2) × (Fin n → ColorIndex)))
    (fun z => normalizedRealAmplitude p (fun i => ε i (z.1 i)) z.2 r s)
    (fun z => G z.1 z.2) A D hA hD (fun z _ => hF z.1 z.2)
    (fun z _ => hG z.1 z.2) (fun z _ => hΔ z.1 z.2)
  simpa only [Fintype.sum_prod_type,Finset.card_univ,all_assignment_count,Nat.cast_pow,Nat.cast_ofNat] using hh

#print axioms normSq_amplitude
#print axioms normalized_squaredNorm_error
end Color.NormalizedAmplitudeModel
