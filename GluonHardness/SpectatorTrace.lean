import GluonHardness.DipoleDuality

/-! Exact partial-trace identities for operators supported on retained indices.
No color-annihilation property is attributed to the reduced density. -/
noncomputable section
namespace Color.SpectatorTrace
open scoped BigOperators

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

def liftMatrix (A : Matrix ι ι ℂ) : Matrix (ι × κ) (ι × κ) ℂ :=
  fun x y => if x.2=y.2 then A x.1 y.1 else 0

def traceOut (ρ : Matrix (ι × κ) (ι × κ) ℂ) : Matrix ι ι ℂ :=
  fun x y => ∑ a : κ, ρ (x,a) (y,a)

omit [Fintype ι] [DecidableEq κ] in
theorem traceOut_add (ρ σ : Matrix (ι × κ) (ι × κ) ℂ) :
    traceOut (ρ+σ) = traceOut ρ+traceOut σ := by
  ext x y
  simp [traceOut,Finset.sum_add_distrib]

omit [Fintype ι] [DecidableEq κ] in
theorem traceOut_sum {α : Type*} [Fintype α]
    (ρ : α → Matrix (ι × κ) (ι × κ) ℂ) :
    traceOut (∑ a, ρ a) = ∑ a, traceOut (ρ a) := by
  ext x y
  simp only [traceOut,Matrix.sum_apply]
  rw [Finset.sum_comm]

/-- A spectator can be traced before or after operators acting only on retained sites. -/
theorem traceOut_supported (A B : Matrix ι ι ℂ) (ρ : Matrix (ι × κ) (ι × κ) ℂ) :
    traceOut (liftMatrix A*ρ*liftMatrix B) = A*traceOut ρ*B := by
  classical
  ext x y
  simp only [traceOut,Matrix.mul_apply,Fintype.sum_prod_type,liftMatrix]
  simp only [mul_ite,ite_mul,zero_mul,mul_zero,Finset.sum_ite_eq',Finset.sum_ite_eq,Finset.mem_univ,if_true]
  simp_rw [Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  rw [Finset.sum_comm]

/-- The same identity for the actual symmetrized dipole density action. -/
theorem traceOut_dipole (A B : Matrix ι ι ℂ) (ρ : Matrix (ι × κ) (ι × κ) ℂ) :
    traceOut (liftMatrix A*ρ*liftMatrix B+liftMatrix B*ρ*liftMatrix A) =
      A*traceOut ρ*B+B*traceOut ρ*A := by
  rw [traceOut_add,traceOut_supported,traceOut_supported]

omit [DecidableEq κ] in
theorem traceOut_trace (ρ : Matrix (ι × κ) (ι × κ) ℂ) :
    Matrix.trace (traceOut ρ) = Matrix.trace ρ := by
  simp [Matrix.trace,Matrix.diag_apply,traceOut,Fintype.sum_prod_type]

#print axioms traceOut_supported
#print axioms traceOut_dipole
#print axioms traceOut_trace

open DipoleWordBounds DepolarizationMixing DipoleDuality

def supportedDipole {r : ℕ} (i j : Fin r)
    (ρ : Matrix (StateConfiguration r × κ) (StateConfiguration r × κ) ℂ) :=
  ∑ a : ColorIndex, (liftMatrix (localAdjoint i a)*ρ*liftMatrix (localAdjoint j a)+
    liftMatrix (localAdjoint j a)*ρ*liftMatrix (localAdjoint i a))

theorem traceOut_supportedDipole {r : ℕ} (i j : Fin r)
    (ρ : Matrix (StateConfiguration r × κ) (StateConfiguration r × κ) ℂ) :
    traceOut (supportedDipole i j ρ) = dipoleMap i j (traceOut ρ) := by
  rw [supportedDipole,traceOut_sum]
  simp only [traceOut_dipole,dipoleMap]

def supportedWord {r : ℕ} : List (Fin r × Fin r) →
    Matrix (StateConfiguration r × κ) (StateConfiguration r × κ) ℂ →
    Matrix (StateConfiguration r × κ) (StateConfiguration r × κ) ℂ
  | [],ρ => ρ
  | ij::w,ρ => supportedWord w (supportedDipole ij.1 ij.2 ρ)

theorem traceOut_supportedWord {r : ℕ} (w : List (Fin r × Fin r))
    (ρ : Matrix (StateConfiguration r × κ) (StateConfiguration r × κ) ℂ) :
    traceOut (supportedWord w ρ) = densityWord w (traceOut ρ) := by
  induction w generalizing ρ with
  | nil => rfl
  | cons ij w ih =>
    rw [supportedWord,ih,traceOut_supportedDipole]
    rfl

/-- Correlated spectators may be traced before a supported word without changing its final scalar. -/
theorem supportedWord_trace {r : ℕ} (w : List (Fin r × Fin r))
    (ρ : Matrix (StateConfiguration r × κ) (StateConfiguration r × κ) ℂ) :
    Matrix.trace (supportedWord w ρ) = Matrix.trace (wordObservable w*traceOut ρ) := by
  rw [← traceOut_trace,traceOut_supportedWord,word_trace_duality]

#print axioms traceOut_supportedWord
#print axioms supportedWord_trace
end Color.SpectatorTrace
