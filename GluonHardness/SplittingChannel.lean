import GluonHardness.LocalChannelPass
import GluonHardness.DipoleDuality

/-! Actual normalized local color splitting and tracing the fresh adjoint index. -/
noncomputable section
namespace Color.SplittingChannel
open DipoleWordBounds DepolarizationMixing LocalChannelPass ThreeLayerTrace AdjointColor DipoleDuality
open scoped Matrix MatrixOrder ComplexOrder

/-- Embed one arbitrary color matrix at one site. -/
def siteEmbedding {r : ℕ} (i : Fin r) (A : LocalMatrix) : StateMatrix r := by
  classical
  exact fun x y => if ∀ s, s ≠ i → x s = y s then A (x i) (y i) else 0

theorem siteEmbedding_tensor {r : ℕ} (i : Fin r) (A : LocalMatrix) :
    siteEmbedding i A = tensorProduct (fun s => if s = i then A else 1) := by
  classical
  ext x y
  by_cases h : ∀ s : Fin r, s ≠ i → x s = y s
  · have ht (s : Fin r) : (if s = i then A else (1 : LocalMatrix)) (x s) (y s) =
        if s = i then A (x i) (y i) else 1 := by
      by_cases hs : s = i
      · subst s; simp
      · simp [hs, Matrix.one_apply, h s hs]
    simp only [siteEmbedding, if_pos h, tensorProduct]
    simp_rw [ht]
    simp
  · obtain ⟨s,hs,hxy⟩ : ∃ s : Fin r, s ≠ i ∧ x s ≠ y s := by
      push_neg at h
      exact h
    simp only [siteEmbedding, if_neg h, tensorProduct]
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ s)
    simp [hs, hxy]

theorem siteEmbedding_mul {r : ℕ} (i : Fin r) (A B : LocalMatrix) :
    siteEmbedding i (A * B) = siteEmbedding i A * siteEmbedding i B := by
  classical
  simp only [siteEmbedding_tensor, tensorProduct_mul]
  congr 1
  funext s
  by_cases h : s = i <;> simp [h]

theorem siteEmbedding_one {r : ℕ} (i : Fin r) : siteEmbedding i 1 = 1 := by
  simp [siteEmbedding_tensor, tensorProduct_one]

theorem siteEmbedding_sum {r : ℕ} {α : Type*} [Fintype α] (i : Fin r)
    (A : α → LocalMatrix) : siteEmbedding i (∑ a, A a) = ∑ a, siteEmbedding i (A a) := by
  classical
  ext x y
  simp only [siteEmbedding, Matrix.sum_apply]
  split <;> simp_all

theorem siteEmbedding_smul {r : ℕ} (i : Fin r) (c : ℂ) (A : LocalMatrix) :
    siteEmbedding i (c • A) = c • siteEmbedding i A := by
  classical
  ext x y
  simp only [siteEmbedding, Matrix.smul_apply, smul_eq_mul]
  split <;> simp_all

theorem siteEmbedding_adjoint {r : ℕ} (i : Fin r) (a : ColorIndex) :
    siteEmbedding i (adjointMatrix a) = localAdjoint i a := rfl

/-- The actual local matrices obey Casimir completeness on the correlated space. -/
theorem localAdjoint_casimir {r : ℕ} (i : Fin r) :
    (∑ a : ColorIndex, localAdjoint i a * localAdjoint i a) =
      (3 : ℂ) • (1 : StateMatrix r) := by
  simp_rw [← siteEmbedding_adjoint, ← siteEmbedding_mul]
  rw [← siteEmbedding_sum, adjoint_casimir_matrix, siteEmbedding_smul, siteEmbedding_one]

def sqrtThree : ℂ := (Real.sqrt 3 : ℝ)

theorem sqrtThree_mul : sqrtThree * sqrtThree = 3 := by
  unfold sqrtThree
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

theorem sqrtThree_star : star sqrtThree = sqrtThree := by simp [sqrtThree]

/-- The fresh adjoint color is retained as an explicit output index. -/
def splittingMatrix {r : ℕ} (i : Fin r) :
    Matrix (StateConfiguration r × ColorIndex) (StateConfiguration r) ℂ :=
  fun x y => localAdjoint i x.2 x.1 y / sqrtThree

/-- Explicit structure-constant entries: G=2f, with the uniform phase -i. -/
theorem splittingMatrix_G {r : ℕ} (i : Fin r)
    (x : StateConfiguration r × ColorIndex) (y : StateConfiguration r) :
    splittingMatrix i x y =
      if ∀ s, s ≠ i → x.1 s = y s then
        -Complex.I * (interpret (G x.2 (x.1 i) (y i)) : ℂ) / (2 * sqrtThree)
      else 0 := by
  classical
  simp only [splittingMatrix, localAdjoint]
  split
  · rw [adjointMatrix_eq]
    ring
  · simp

theorem splittingMatrix_isometry {r : ℕ} (i : Fin r) :
    (splittingMatrix i).conjTranspose * splittingMatrix i = 1 := by
  ext x y
  have h := congrFun (congrFun (localAdjoint_casimir i) x) y
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at h
  change (∑ z : StateConfiguration r × ColorIndex,
    star (localAdjoint i z.2 z.1 x / sqrtThree) *
      (localAdjoint i z.2 z.1 y / sqrtThree)) = _
  simp only [Fintype.sum_prod_type, star_div₀, sqrtThree_star, div_mul_div_comm, sqrtThree_mul]
  have hh (a : ColorIndex) (z : StateConfiguration r) :
      star (localAdjoint i a z x) = localAdjoint i a x z :=
    congrFun (congrFun (localAdjoint_hermitian i a) x) z
  simp_rw [hh]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_div]
  rw [h]
  ring

/-- The retained color density, with the Casimir normalization included. -/
def splittingDensity {r : ℕ} (i : Fin r) (ρ : StateMatrix r) :
    Matrix (StateConfiguration r × ColorIndex) (StateConfiguration r × ColorIndex) ℂ :=
  splittingMatrix i * ρ * (splittingMatrix i).conjTranspose

theorem splittingDensity_entry {r : ℕ} (i : Fin r) (ρ : StateMatrix r)
    (x y : StateConfiguration r) (a b : ColorIndex) :
    splittingDensity i ρ (x,a) (y,b) =
      (localAdjoint i a * ρ * localAdjoint i b) x y / 3 := by
  simp only [splittingDensity, Matrix.mul_apply, Matrix.conjTranspose_apply, splittingMatrix,
    star_div₀, sqrtThree_star, Finset.sum_mul]
  have hh (z : StateConfiguration r) : star (localAdjoint i b y z) = localAdjoint i b z y :=
    congrFun (congrFun (localAdjoint_hermitian i b) z) y
  simp_rw [hh]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro z hz
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro w hw
  calc
    _ = (localAdjoint i a x w * ρ w z * localAdjoint i b z y) /
        (sqrtThree * sqrtThree) := by ring
    _ = _ := by rw [sqrtThree_mul]

/-- Tracing the actual fresh color gives exactly the local depolarizing channel. -/
theorem traceAuxiliary_splitting {r : ℕ} (i : Fin r) (ρ : StateMatrix r) :
    traceAuxiliary (splittingDensity i ρ) = localChannel i ρ := by
  ext x y
  simp only [traceAuxiliary, splittingDensity_entry, localChannel_eq,
    Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, ← Finset.sum_div]
  ring

/-- Exact comparison with the existing symmetrized same-parent color block. -/
theorem splittingDensity_eq_emission {r : ℕ} (i : Fin r) (ρ : StateMatrix r) :
    splittingDensity i ρ = (1 / (6 : ℂ)) • emissionDensity i i ρ := by
  ext ⟨x,a⟩ ⟨y,b⟩
  simp only [splittingDensity_entry, Matrix.smul_apply, smul_eq_mul,
    emissionDensity, Matrix.add_apply]
  ring

theorem splittingDensity_posSemidef {r : ℕ} (i : Fin r) (ρ : StateMatrix r)
    (hρ : ρ.PosSemidef) : (splittingDensity i ρ).PosSemidef :=
  hρ.mul_mul_conjTranspose_same (splittingMatrix i)

theorem splittingDensity_trace {r : ℕ} (i : Fin r) (ρ : StateMatrix r) :
    Matrix.trace (splittingDensity i ρ) = Matrix.trace ρ := by
  rw [splittingDensity, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    splittingMatrix_isometry, Matrix.one_mul]

theorem traceAuxiliary_trace {r : ℕ}
    (R : Matrix (StateConfiguration r × ColorIndex) (StateConfiguration r × ColorIndex) ℂ) :
    Matrix.trace (traceAuxiliary R) = Matrix.trace R := by
  simp only [Matrix.trace, Matrix.diag_apply, traceAuxiliary, Fintype.sum_prod_type]

theorem traceAuxiliary_posSemidef {r : ℕ}
    (R : Matrix (StateConfiguration r × ColorIndex) (StateConfiguration r × ColorIndex) ℂ)
    (hR : R.PosSemidef) : (traceAuxiliary R).PosSemidef := by
  have he : traceAuxiliary R = ∑ a : ColorIndex,
      R.submatrix (fun x => (x,a)) (fun y => (y,a)) := by
    ext x y
    simp only [traceAuxiliary, Matrix.sum_apply, Matrix.submatrix_apply]
  rw [he]
  exact Finset.sum_induction _ Matrix.PosSemidef
    (fun _ _ hA hB => hA.add hB) Matrix.PosSemidef.zero
    (fun a _ => hR.submatrix (fun x => (x,a)))

/-- Local channel positivity follows from the actual splitting and partial trace. -/
theorem localChannel_posSemidef {r : ℕ} (i : Fin r) (ρ : StateMatrix r)
    (hρ : ρ.PosSemidef) : (localChannel i ρ).PosSemidef := by
  rw [← traceAuxiliary_splitting]
  exact traceAuxiliary_posSemidef _ (splittingDensity_posSemidef i ρ hρ)

theorem localChannel_trace {r : ℕ} (i : Fin r) (ρ : StateMatrix r) :
    Matrix.trace (localChannel i ρ) = Matrix.trace ρ := by
  rw [← traceAuxiliary_splitting, traceAuxiliary_trace, splittingDensity_trace]

#print axioms localAdjoint_casimir
#print axioms splittingMatrix_G
#print axioms splittingMatrix_isometry
#print axioms splittingDensity_entry
#print axioms traceAuxiliary_splitting
#print axioms splittingDensity_eq_emission
#print axioms splittingDensity_posSemidef
#print axioms splittingDensity_trace
#print axioms localChannel_posSemidef
#print axioms localChannel_trace
end Color.SplittingChannel
