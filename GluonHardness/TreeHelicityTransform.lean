import GluonHardness.TreeInclusiveBasis

/-! The tensor product of the two-state circular-polarization coefficient map.
This is an explicit multilinear extension of the real-basis amplitude table;
agreement with a separate complex diagram recursion is not assumed here. -/
noncomputable section
set_option maxHeartbeats 400000
namespace Color.TreeHelicityTransform
open FourGluonSeed TreeAmplitudeModel TreeInclusiveObservable
open PhysicalPolarizationCompleteness
open scoped BigOperators

def coefficient (a b : Fin 2) : ℂ := helicity (fun k => if k=b then 1 else 0) a

theorem coefficient_orthogonal (b c : Fin 2) :
    (∑ a, coefficient a b * star (coefficient a c)) = if b=c then 1 else 0 := by
  simp only [coefficient]
  rw [helicity_sum]
  fin_cases b <;> fin_cases c <;> norm_num [Fin.sum_univ_succ]

def tensorCoefficient {n : ℕ} (a b : Fin n → Fin 2) : ℂ :=
  ∏ i, coefficient (a i) (b i)

theorem tensorCoefficient_orthogonal {n : ℕ} (b c : Fin n → Fin 2) :
    (∑ a, tensorCoefficient a b * star (tensorCoefficient a c)) =
      if b=c then 1 else 0 := by
  classical
  simp only [tensorCoefficient,star_prod,← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i a => coefficient a (b i) * star (coefficient a (c i)))]
  simp_rw [coefficient_orthogonal]
  by_cases h : b=c
  · simp [h]
  · rw [if_neg h]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

def transform {n : ℕ} (A : (Fin n → Fin 2) → ℂ) (a : Fin n → Fin 2) : ℂ :=
  ∑ b, tensorCoefficient a b * A b

theorem transform_inner {n : ℕ} (A B : (Fin n → Fin 2) → ℂ) :
    (∑ a, transform A a * star (transform B a)) = ∑ b, A b * star (B b) := by
  classical
  simp only [transform,star_sum,star_mul,Finset.sum_mul,Finset.mul_sum]
  conv_lhs =>
    arg 2
    ext a
    rw [Finset.sum_comm]
  calc
    (∑ a : Fin n → Fin 2, ∑ b : Fin n → Fin 2, ∑ c : Fin n → Fin 2, tensorCoefficient a b * A b *
        (star (B c) * star (tensorCoefficient a c))) =
      ∑ b : Fin n → Fin 2, ∑ c : Fin n → Fin 2, (∑ a : Fin n → Fin 2, tensorCoefficient a b * star (tensorCoefficient a c)) *
        (A b * star (B c)) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro c _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      ring
    _ = _ := by
      simp_rw [tensorCoefficient_orthogonal]
      simp

theorem transform_normSq {n : ℕ} (A : (Fin n → Fin 2) → ℂ) :
    (∑ a, Complex.normSq (transform A a)) = ∑ b, Complex.normSq (A b) := by
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_sum,Complex.star_def,Complex.mul_conj] using transform_inner A A

/-- Explicit coefficient-wise complex extension in every external leg. -/
def coefficientAmplitude {n : ℕ} (p : Fin n → R4) (e : Fin n → Fin 2 → R4)
    (Z : Fin n → Fin 2 → ℂ) (c : Fin n → ColorIndex) (root : Fin n) : ℂ :=
  ∑ b : Fin n → Fin 2, (∏ i, Z i (b i)) * amplitude p (fun i => e i (b i)) c root

theorem coefficientAmplitude_basis {n : ℕ} (p : Fin n → R4)
    (e : Fin n → Fin 2 → R4) (a : Fin n → Fin 2) (c : Fin n → ColorIndex)
    (root : Fin n) :
    coefficientAmplitude p e (fun i b => if b=a i then 1 else 0) c root =
      amplitude p (fun i => e i (a i)) c root := by
  classical
  have hd (b : Fin n → Fin 2) :
      (∏ i, (if b i=a i then 1 else 0 : ℂ)) = if b=a then 1 else 0 := by
    by_cases h : b=a
    · simp [h]
    · rw [if_neg h]
      obtain ⟨i,hi⟩ := Function.ne_iff.mp h
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
  simp only [coefficientAmplitude,hd]
  simp

def helicityAmplitude {n : ℕ} (p : Fin n → R4) (e : Fin n → Fin 2 → R4)
    (a : Fin n → Fin 2) (c : Fin n → ColorIndex) (root : Fin n) : ℂ :=
  coefficientAmplitude p e (fun i => coefficient (a i)) c root

theorem helicityAmplitude_eq_transform {n : ℕ} (p : Fin n → R4)
    (e : Fin n → Fin 2 → R4) (a : Fin n → Fin 2) (c : Fin n → ColorIndex)
    (root : Fin n) : helicityAmplitude p e a c root =
      transform (fun b => amplitude p (fun i => e i (b i)) c root) a := rfl

/-- The complete all-color, all-circular-label coefficient sum has the literal
real-basis inclusive squared norm. No physical assumptions are needed for this
finite unitary identity. -/
theorem helicity_squaredNorm {n : ℕ} (p : Fin n → R4)
    (e : Fin n → Fin 2 → R4) (root : Fin n) :
    (∑ a : Fin n → Fin 2, ∑ c : Fin n → ColorIndex,
      Complex.normSq (helicityAmplitude p e a c root)) = squaredNorm p e root := by
  unfold squaredNorm
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  simp only [helicityAmplitude_eq_transform]
  exact transform_normSq _

#print axioms coefficient_orthogonal
#print axioms tensorCoefficient_orthogonal
#print axioms transform_inner
#print axioms transform_normSq
#print axioms coefficientAmplitude_basis
#print axioms helicity_squaredNorm
end Color.TreeHelicityTransform
