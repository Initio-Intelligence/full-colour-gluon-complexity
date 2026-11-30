import GluonHardness.DipoleWordBounds

noncomputable section
namespace Color.DipoleDuality
open DipoleWordBounds DepolarizationMixing

/-- The color-retaining symmetrized emission block, before tracing the fresh
adjoint index. Coupling and kinematic factors are not included in this map. -/
def emissionDensity {r : ℕ} (i j : Fin r) (ρ : StateMatrix r) :
    Matrix (StateConfiguration r × ColorIndex) (StateConfiguration r × ColorIndex) ℂ :=
  fun x y => (localAdjoint i x.2 * ρ * localAdjoint j y.2 +
    localAdjoint j x.2 * ρ * localAdjoint i y.2) x.1 y.1

def traceAuxiliary {r : ℕ}
    (ρ : Matrix (StateConfiguration r × ColorIndex) (StateConfiguration r × ColorIndex) ℂ) :
    StateMatrix r := fun x y => ∑ a : ColorIndex, ρ (x,a) (y,a)

theorem traceAuxiliary_emission {r : ℕ} (i j : Fin r) (ρ : StateMatrix r) :
    traceAuxiliary (emissionDensity i j ρ) = dipoleMap i j ρ := by
  ext x y
  simp only [traceAuxiliary, emissionDensity, dipoleMap, Matrix.sum_apply]

theorem trace_cycle_four {ι : Type*} [Fintype ι]
    (A B C D : Matrix ι ι ℂ) :
    Matrix.trace (A * (B*C*D)) = Matrix.trace (D*A*B*C) := by
  rw [← Matrix.mul_assoc A (B*C) D, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- The literal dipole map is self-dual for the bilinear trace pairing. -/
theorem dipole_trace_duality {r : ℕ} (i j : Fin r) (O ρ : StateMatrix r) :
    Matrix.trace (O * dipoleMap i j ρ) = Matrix.trace (dipoleMap i j O * ρ) := by
  unfold dipoleMap
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum,
    Matrix.mul_add, Matrix.add_mul, Matrix.trace_add]
  apply Finset.sum_congr rfl
  intro a _
  rw [trace_cycle_four, trace_cycle_four]
  exact add_comm _ _

/-- Chronological density evolution: the head map acts first. -/
def densityWord {r : ℕ} : List (Fin r × Fin r) → StateMatrix r → StateMatrix r
  | [], ρ => ρ
  | ij :: w, ρ => densityWord w (dipoleMap ij.1 ij.2 ρ)

/-- The recursive observable order is dual to chronological density order. -/
theorem word_trace_duality {r : ℕ} (w : List (Fin r × Fin r)) (ρ : StateMatrix r) :
    Matrix.trace (wordObservable w * ρ) = Matrix.trace (densityWord w ρ) := by
  induction w generalizing ρ with
  | nil => simp [wordObservable, densityWord]
  | cons ij w ih =>
    rw [wordObservable, ← dipole_trace_duality, ih]
    rfl

#print axioms traceAuxiliary_emission
#print axioms dipole_trace_duality
#print axioms word_trace_duality
end Color.DipoleDuality
