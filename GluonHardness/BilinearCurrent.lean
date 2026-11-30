import GluonHardness.ColorConservation
import GluonHardness.AngularCurrentLimit

/-! Bilinear continuation of actual retained currents preserves full color conservation. -/
noncomputable section
namespace Color.BilinearCurrent
open DipoleWordBounds DepolarizationMixing InclusiveCurrent SoftCurrentKernel ColorConservation
open AngularCurrentLimit
open scoped BigOperators

def crossDensity {r : ℕ} (u v : Fin r → ℂ) (ρ : StateMatrix r) :=
  currentMatrix u*ρ*(currentMatrix v).conjTranspose

theorem crossDensity_entry {r : ℕ} (u v : Fin r → ℂ) (ρ : StateMatrix r)
    (x y : StateConfiguration r) (a b : ColorIndex) :
    crossDensity u v ρ (x,a) (y,b) =
      (currentBlock u a*ρ*(currentBlock v b).conjTranspose) x y := by
  simp only [crossDensity,currentMatrix,Matrix.mul_apply,Matrix.conjTranspose_apply]

theorem crossBlock_kernel {r : ℕ} (u v : Fin r → ℂ) (ρ : StateMatrix r) (a b : ColorIndex) :
    currentBlock u a*ρ*(currentBlock v b).conjTranspose =
      block (fun i j => u i*star (v j)) ρ a b := by
  simp only [currentBlock,block,Matrix.conjTranspose_sum,Matrix.conjTranspose_smul,
    LocalChannelPass.localAdjoint_hermitian,Matrix.sum_mul,Matrix.mul_sum,
    Matrix.smul_mul,Matrix.mul_smul,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  simp only [mul_comm]

theorem crossDensity_conservation {r : ℕ} (u v : Fin r → ℂ) (ρ : StateMatrix r)
    (b : ColorIndex) (hL : totalCharge r b*ρ = 0) (hR : ρ*totalCharge r b = 0) :
    retainedCharge r b*crossDensity u v ρ = 0 ∧ crossDensity u v ρ*retainedCharge r b = 0 := by
  constructor
  · rw [crossDensity,← Matrix.mul_assoc,← Matrix.mul_assoc,currentMatrix_intertwines,
      Matrix.mul_assoc (currentMatrix u) (totalCharge r b) ρ,hL,Matrix.mul_zero,Matrix.zero_mul]
  · have h := congrArg Matrix.conjTranspose (currentMatrix_intertwines v b)
    simp only [Matrix.conjTranspose_mul,totalCharge_hermitian,retainedCharge_hermitian] at h
    rw [crossDensity,Matrix.mul_assoc,h,← Matrix.mul_assoc,
      Matrix.mul_assoc (currentMatrix u) ρ (totalCharge r b),hR,Matrix.mul_zero,Matrix.zero_mul]

theorem retainedCross_eq_crossDensity {r : ℕ} (A B : Fin r → ℂ) (ρ : StateMatrix r) :
    retainedCross A B ρ = reindexDensity
      (crossDensity A (fun i => star (B i)) ρ+crossDensity B (fun i => star (A i)) ρ) := by
  ext x y
  obtain ⟨⟨X,a⟩,rfl⟩ := (RetainedGrowth.configurationSuccEquiv r).surjective x
  obtain ⟨⟨Y,b⟩,rfl⟩ := (RetainedGrowth.configurationSuccEquiv r).surjective y
  simp only [retainedCross,reindexDensity,Matrix.submatrix_apply,Matrix.add_apply,
    Equiv.symm_apply_apply,crossDensity_entry,crossBlock_kernel,star_star,block_add]

theorem retainedCross_conservation {r : ℕ} (A B : Fin r → ℂ) (ρ : StateMatrix r)
    (b : ColorIndex) (hL : totalCharge r b*ρ = 0) (hR : ρ*totalCharge r b = 0) :
    totalCharge (r+1) b*retainedCross A B ρ = 0 ∧ retainedCross A B ρ*totalCharge (r+1) b = 0 := by
  rw [retainedCross_eq_crossDensity]
  apply reindexDensity_color_conservation
  · rw [Matrix.mul_add,(crossDensity_conservation _ _ _ _ hL hR).1,
      (crossDensity_conservation _ _ _ _ hL hR).1,zero_add]
  · rw [Matrix.add_mul,(crossDensity_conservation _ _ _ _ hL hR).2,
      (crossDensity_conservation _ _ _ _ hL hR).2,zero_add]

theorem rawEvolution_conservation {h : ℕ} (hardZ hardW : Fin h → ℂ)
    (parentZ parentW : ∀ k : ℕ, Fin h ⊕ Fin k) (ρ₀ : StateMatrix h)
    (hρ : ∀ b, totalCharge h b*ρ₀ = 0 ∧ ρ₀*totalCharge h b = 0)
    (n : ℕ) (u : ℂ) (b : ColorIndex) :
    totalCharge (h+n) b*rawEvolution hardZ hardW parentZ parentW ρ₀ n u = 0 ∧
      rawEvolution hardZ hardW parentZ parentW ρ₀ n u*totalCharge (h+n) b = 0 := by
  induction n with
  | zero => exact hρ b
  | succ n ih =>
    have ht := retainedCross_conservation (rawWeight hardZ parentZ n u)
      (rawWeight hardW parentW n u) (rawEvolution hardZ hardW parentZ parentW ρ₀ n u) b ih.1 ih.2
    constructor
    · change totalCharge (h+n+1) b * ((1/2 : ℂ) •
        retainedCross (rawWeight hardZ parentZ n u) (rawWeight hardW parentW n u)
          (rawEvolution hardZ hardW parentZ parentW ρ₀ n u)) = 0
      rw [Matrix.mul_smul,ht.1,smul_zero]
    · change ((1/2 : ℂ) •
        retainedCross (rawWeight hardZ parentZ n u) (rawWeight hardW parentW n u)
          (rawEvolution hardZ hardW parentZ parentW ρ₀ n u)) * totalCharge (h+n+1) b = 0
      rw [Matrix.smul_mul,ht.2,smul_zero]

#print axioms crossDensity_conservation
#print axioms retainedCross_eq_crossDensity
#print axioms retainedCross_conservation
#print axioms rawEvolution_conservation
end Color.BilinearCurrent
