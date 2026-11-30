import GluonHardness.SpectatorTrace
import GluonHardness.AngularCurrentLimit
import GluonHardness.TensorProductAlgebra

/-! Move traces through actual retained-site embeddings, with all index maps explicit. -/
noncomputable section
namespace Color.RetainedWordTrace
open DipoleWordBounds DepolarizationMixing RetainedGrowth AngularCurrentLimit SpectatorTrace
open ThreeLayerTrace DipoleDuality
open scoped BigOperators

def splitMatrix (r : ℕ) (A : StateMatrix (r+1)) :=
  A.submatrix (configurationSuccEquiv r) (configurationSuccEquiv r)

theorem splitMatrix_mul (r : ℕ) (A B : StateMatrix (r+1)) :
    splitMatrix r (A*B) = splitMatrix r A*splitMatrix r B := by
  ext x y
  simp only [splitMatrix,Matrix.submatrix_apply,Matrix.mul_apply]
  exact ((configurationSuccEquiv r).sum_comp
    (fun z => A (configurationSuccEquiv r x) z*B z (configurationSuccEquiv r y))).symm

theorem splitMatrix_add (r : ℕ) (A B : StateMatrix (r+1)) :
    splitMatrix r (A+B) = splitMatrix r A+splitMatrix r B := rfl

theorem splitMatrix_sum {α : Type*} [Fintype α] (r : ℕ) (A : α → StateMatrix (r+1)) :
    splitMatrix r (∑ a, A a) = ∑ a, splitMatrix r (A a) := by
  ext x y
  simp only [splitMatrix, Matrix.submatrix_apply, Matrix.sum_apply]

theorem splitMatrix_localAdjoint {r : ℕ} (i : Fin r) (a : ColorIndex) :
    splitMatrix r (localAdjoint i.castSucc a) = liftMatrix (localAdjoint i a) := by
  ext X Y
  rcases X with ⟨x,b⟩
  rcases Y with ⟨y,c⟩
  simp only [splitMatrix,Matrix.submatrix_apply,← tensorProduct_localAdjoint,tensorProduct,
    Fin.prod_univ_castSucc]
  simp [localFactors,configurationSuccEquiv_old,configurationSuccEquiv_fresh,
    Ne.symm (Fin.castSucc_ne_last i),Matrix.one_apply,liftMatrix,tensorProduct,mul_ite]

def traceLast (r : ℕ) (ρ : StateMatrix (r+1)) : StateMatrix r := traceOut (splitMatrix r ρ)

theorem traceLast_selected {r : ℕ} (i j : Fin r) (ρ : StateMatrix r) :
    traceLast r (retainedSelected i j ρ) = dipoleMap i j ρ := by
  ext x y
  simp only [traceLast,traceOut,splitMatrix,retainedSelected,Matrix.submatrix_apply,
    Equiv.symm_apply_apply]
  exact congrFun (congrFun (traceAuxiliary_emission i j ρ) x) y

theorem traceLast_dipole {r : ℕ} (i j : Fin r) (ρ : StateMatrix (r+1)) :
    traceLast r (dipoleMap i.castSucc j.castSucc ρ) = dipoleMap i j (traceLast r ρ) := by
  simp only [traceLast,dipoleMap,splitMatrix_sum,splitMatrix_add,splitMatrix_mul,
    splitMatrix_localAdjoint,traceOut_sum,traceOut_add,traceOut_supported]

theorem traceLast_trace (r : ℕ) (ρ : StateMatrix (r+1)) :
    Matrix.trace (traceLast r ρ) = Matrix.trace ρ := by
  rw [traceLast,traceOut_trace]
  exact (configurationSuccEquiv r).sum_comp (fun x => ρ x x)

/-- Only original-site maps are moved across the trace over the fresh color. -/
theorem traceLast_densityWord {r : ℕ} (w : List (Fin r × Fin r))
    (ρ : StateMatrix (r+1)) :
    traceLast r (densityWord (w.map (fun ij => (ij.1.castSucc, ij.2.castSucc))) ρ) =
      densityWord w (traceLast r ρ) := by
  induction w generalizing ρ with
  | nil => rfl
  | cons ij w ih =>
    simp only [List.map_cons, densityWord]
    rw [ih, traceLast_dipole]

theorem selected_then_supported_word_trace {r : ℕ} (i j : Fin r)
    (w : List (Fin r × Fin r)) (ρ : StateMatrix r) :
    Matrix.trace (densityWord (w.map (fun ij => (ij.1.castSucc, ij.2.castSucc)))
      (retainedSelected i j ρ)) = Matrix.trace (wordObservable ((i,j)::w) * ρ) := by
  rw [← traceLast_trace r, traceLast_densityWord, traceLast_selected, word_trace_duality]
  rfl

/-- Original sites remain at their original positions after any number of emissions. -/
def oldSite (r : ℕ) : (n : ℕ) → Fin r → Fin (r+n)
  | 0, i => i
  | n+1, i => (oldSite r n i).castSucc

def traceTail (r : ℕ) : (n : ℕ) → StateMatrix (r+n) → StateMatrix r
  | 0, ρ => ρ
  | n+1, ρ => traceTail r n (traceLast (r+n) ρ)

theorem traceTail_dipole (r n : ℕ) (i j : Fin r) (ρ : StateMatrix (r+n)) :
    traceTail r n (dipoleMap (oldSite r n i) (oldSite r n j) ρ) =
      dipoleMap i j (traceTail r n ρ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [traceTail, oldSite, traceLast_dipole]
    exact ih _

theorem traceTail_trace (r n : ℕ) (ρ : StateMatrix (r+n)) :
    Matrix.trace (traceTail r n ρ) = Matrix.trace ρ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [traceTail, ih, traceLast_trace]

def GrowingState (r : ℕ) := (n : ℕ) × StateMatrix (r+n)

def reduced {r : ℕ} (s : GrowingState r) : StateMatrix r := traceTail r s.1 s.2

def advance {r : ℕ} (ij : Fin r × Fin r) (s : GrowingState r) : GrowingState r :=
  ⟨s.1+1, retainedSelected (oldSite r s.1 ij.1) (oldSite r s.1 ij.2) s.2⟩

theorem reduced_advance {r : ℕ} (ij : Fin r × Fin r) (s : GrowingState r) :
    reduced (advance ij s) = dipoleMap ij.1 ij.2 (reduced s) := by
  simp only [reduced, advance, traceTail, traceLast_selected, traceTail_dipole]

def retainedWord {r : ℕ} : List (Fin r × Fin r) → GrowingState r → GrowingState r
  | [], s => s
  | ij::w, s => retainedWord w (advance ij s)

theorem reduced_retainedWord {r : ℕ} (w : List (Fin r × Fin r)) (s : GrowingState r) :
    reduced (retainedWord w s) = densityWord w (reduced s) := by
  induction w generalizing s with
  | nil => rfl
  | cons ij w ih => rw [retainedWord, ih, reduced_advance]; rfl

theorem retainedWord_trace {r : ℕ} (w : List (Fin r × Fin r)) (s : GrowingState r) :
    Matrix.trace (retainedWord w s).2 = Matrix.trace (wordObservable w * reduced s) := by
  rw [word_trace_duality, ← reduced_retainedWord]
  exact (traceTail_trace r (retainedWord w s).1 (retainedWord w s).2).symm

#print axioms splitMatrix_localAdjoint
#print axioms traceLast_selected
#print axioms traceLast_dipole
#print axioms traceLast_trace
#print axioms traceLast_densityWord
#print axioms selected_then_supported_word_trace
#print axioms traceTail_dipole
#print axioms traceTail_trace
#print axioms reduced_retainedWord
#print axioms retainedWord_trace
end Color.RetainedWordTrace
