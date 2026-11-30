import GluonHardness.PhysicalPolarizationCompleteness

/-! Individual circular responses after summing daughters of a real splitting
amplitude. A phase can vary across daughter states but is common to the two
parent polarizations for each fixed daughter state. -/
noncomputable section
namespace Color.InclusiveCircularResponse
open PhysicalPolarizationCompleteness
open scoped BigOperators

/-- A common phase cancels from every entry of the inclusive Gram matrix. -/
theorem gram_real {D : Type*} [Fintype D] (r : D → Fin 2 → ℝ) (u : D → ℂ)
    (hu : ∀ d, u d * star (u d) = 1) (b c : Fin 2) :
    (∑ d, (u d * r d b) * star (u d * r d c)) =
      ((∑ d, r d b * r d c : ℝ) : ℂ) := by
  push_cast
  apply Finset.sum_congr rfl
  intro d _
  simp only [star_mul, Complex.star_def, Complex.conj_ofReal]
  have h := hu d
  rw [Complex.star_def] at h
  linear_combination ((r d b : ℂ) * r d c) * h

theorem gram_symmetric {D : Type*} [Fintype D] (r : D → Fin 2 → ℝ) (b c : Fin 2) :
    ∑ d, r d b * r d c = ∑ d, r d c * r d b := by simp [mul_comm]

private theorem real_helicity_pair (r : Fin 2 → ℝ) (a : Fin 2) :
    star (helicity (fun b => (r b : ℂ)) a) = helicity (fun b => (r b : ℂ)) (1-a) := by
  fin_cases a <;> simp [helicity, Complex.conj_I]; ring

theorem helicity_common_phase (u : ℂ) (A : Fin 2 → ℂ) (a : Fin 2) :
    helicity (fun b => u * A b) a = u * helicity A a := by
  unfold helicity
  split <;> ring

/-- Each circular sign receives exactly half of the inclusive linear-basis trace. -/
theorem response_eq_half_trace {D : Type*} [Fintype D] (r : D → Fin 2 → ℝ)
    (u : D → ℂ) (hu : ∀ d, u d * star (u d) = 1) (a : Fin 2) :
    (∑ d, helicity (fun b => u d * r d b) a *
             star (helicity (fun b => u d * r d b) a)) =
      (∑ d, ∑ b, ((r d b : ℂ)^2)) / 2 := by
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro d _
  rw [helicity_common_phase, star_mul]
  let A : Fin 2 → ℂ := fun b => r d b
  change u d * helicity A a * (star (helicity A a) * star (u d)) = _
  rw [show u d * helicity A a * (star (helicity A a) * star (u d)) =
    (u d * star (u d)) * (helicity A a * star (helicity A a)) by ring, hu, one_mul]
  have hs := helicity_sum A A
  have h0 : star (helicity A 0) = helicity A 1 := by simpa using real_helicity_pair (r d) 0
  have h1 : star (helicity A 1) = helicity A 0 := by simpa using real_helicity_pair (r d) 1
  simp only [Fin.sum_univ_two, h0, h1] at hs
  simp only [A, Complex.star_def, Complex.conj_ofReal] at hs
  fin_cases a <;> simp only [Fin.zero_eta, Fin.mk_one, h0, h1, Fin.sum_univ_two, A] <;>
    linear_combination hs / 2

open FourGluonSeed TreeAmplitudeModel TreeRootIndependence

/-- The actual amputated tree current has real linear polarizations and the
explicit common Feynman phase. Sum over any finite collection of daughter
colors and real polarization assignments, keeping the parent circular sign. -/
theorem tree_response_eq_half_trace {D : Type*} [Fintype D] {n : ℕ}
    (p : Fin n → R4) (ε : D → Fin n → R4) (c : D → Fin n → ColorIndex)
    (S : Finset (Fin n)) (root : Fin n) (basis : Fin 2 → R4) (a : Fin 2) :
    (∑ d, complexifiedRootAmplitude p (ε d) (c d) S root (helicityVector basis a) *
      star (complexifiedRootAmplitude p (ε d) (c d) S root (helicityVector basis a))) =
    (∑ d, ∑ b, supportedAmplitude p (Function.update (ε d) root (basis b)) (c d) S root *
      star (supportedAmplitude p (Function.update (ε d) root (basis b)) (c d) S root)) / 2 := by
  let r (d : D) (b : Fin 2) := dot (basis b) (amputatedCurrent p (ε d) (c d) (S.erase root) (c d root))
  let u := -(Complex.I^(S.card-3))
  have hu : u * star u = 1 := phase_norm _
  simp only [complexifiedRootAmplitude_helicity, supported_root_eval]
  change (∑ d, helicity (fun b => u * r d b) a * star (helicity (fun b => u * r d b) a)) =
    (∑ d, ∑ b, (u * (r d b : ℂ)) * star (u * (r d b : ℂ))) / 2
  rw [response_eq_half_trace r (fun _ => u) (fun _ => hu)]
  congr 1
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro b _
  simp only [star_mul, Complex.star_def, Complex.conj_ofReal]
  rw [Complex.star_def] at hu
  linear_combination -((r d b : ℂ)^2)*hu

#print axioms tree_response_eq_half_trace
#print axioms gram_real
#print axioms gram_symmetric
#print axioms response_eq_half_trace
end Color.InclusiveCircularResponse
