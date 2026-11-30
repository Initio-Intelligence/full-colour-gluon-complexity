import GluonHardness.ProjectedParkeTaylor
import GluonHardness.FixedCouplingTreeMagnitude

/-! A normalized product of adjoint directions at one fixed helicity bounds the
actual inclusive observable by finite Cauchy–Schwarz. -/
noncomputable section
namespace Color.ColorProjectionBound
open ProjectedColorChain FourGluonSeed
open scoped BigOperators

def cartan (i : ColorIndex) : ℂ := if i=2 then 1 else 0

private theorem negative_unit : ∑ i : ColorIndex, Complex.normSq (negative i) = 1 := by
  have h := congrArg Complex.re dual_pair
  simpa [dotProduct, positive,Complex.star_def,Complex.conj_mul', ← Complex.ofReal_pow,Complex.sq_norm] using h

private theorem positive_unit : ∑ i : ColorIndex, Complex.normSq (positive i) = 1 := by
  simpa [positive,Complex.star_def] using negative_unit

def direction {n : ℕ} (a b i : Fin n) : ColorIndex → ℂ :=
  if i=a then positive else if i=b then negative else cartan

theorem direction_unit {n : ℕ} (a b i : Fin n) : ∑ c, Complex.normSq (direction a b i c) = 1 := by
  unfold direction
  split
  · exact positive_unit
  split
  · exact negative_unit
  · simp [cartan]

def tensor {n : ℕ} (u : Fin n → ColorIndex → ℂ) (c : Fin n → ColorIndex) := ∏ i, u i (c i)
def contract {n : ℕ} (u : Fin n → ColorIndex → ℂ) (A : (Fin n → ColorIndex) → ℂ) :=
  ∑ c, tensor u c * A c

theorem tensor_unit {n : ℕ} (u : Fin n → ColorIndex → ℂ)
    (hu : ∀ i,∑ c, Complex.normSq (u i c)=1) : ∑ c,Complex.normSq (tensor u c)=1 := by
  simp only [tensor,map_prod]
  rw [← Fintype.prod_sum (fun (i : Fin n) (c : ColorIndex) => Complex.normSq (u i c))]
  simp [hu]

theorem contraction_le {n : ℕ} (u : Fin n → ColorIndex → ℂ)
    (hu : ∀ i,∑ c, Complex.normSq (u i c)=1) (A : (Fin n → ColorIndex) → ℂ) :
    Complex.normSq (contract u A) ≤ ∑ c,Complex.normSq (A c) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n → ColorIndex))
    (fun c => ‖tensor u c‖) (fun c => ‖A c‖)
  simp only [Complex.sq_norm,tensor_unit u hu,one_mul] at h
  have tri := norm_sum_le (Finset.univ : Finset (Fin n → ColorIndex)) (fun c => tensor u c*A c)
  simp only [norm_mul] at tri
  rw [← Complex.sq_norm]
  exact (pow_le_pow_left₀ (norm_nonneg _) tri 2).trans h

def helicityComponent {n : ℕ} (g : ℂ) (p : Fin n → R4) (e : Fin n → Fin 2 → R4)
    (h : Fin n → Fin 2) (root : Fin n) (c : Fin n → ColorIndex) :=
  TreeCouplingAmplitude.amplitude g p
    (fun i => PhysicalPolarizationCompleteness.helicityVector (e i) (h i)) c root

theorem physical_contraction {n : ℕ} (g : ℂ) (p : Fin n → R4) (e : Fin n → Fin 2 → R4)
    (h : Fin n → Fin 2) (a b root : Fin n) :
    Complex.normSq (contract (direction a b) (helicityComponent g p e h root)) ≤
      FixedCouplingTreeMagnitude.helicityNorm g p e root := by
  refine (contraction_le _ (direction_unit a b) _).trans ?_
  exact Finset.single_le_sum (f := fun k => ∑ c,Complex.normSq (helicityComponent g p e k root c))
    (fun i _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ h)

end Color.ColorProjectionBound
