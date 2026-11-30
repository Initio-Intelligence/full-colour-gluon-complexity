import GluonHardness.PolarizationKernel
import GluonHardness.LocalChannelPass

/-! Actual color-retaining current matrices and inclusive density blocks. -/
noncomputable section
namespace Color.InclusiveCurrent
open DipoleWordBounds SoftCurrentKernel LocalChannelPass DepolarizationMixing
open scoped MatrixOrder ComplexOrder BigOperators

def currentBlock {r : ℕ} (u : Fin r → ℂ) (a : ColorIndex) : StateMatrix r :=
  ∑ i, u i • localAdjoint i a

def currentMatrix {r : ℕ} (u : Fin r → ℂ) :
    Matrix (StateConfiguration r × ColorIndex) (StateConfiguration r) ℂ :=
  fun x y => currentBlock u x.2 x.1 y

def currentDensity {r : ℕ} (u : Fin r → ℂ) (ρ : StateMatrix r) :
    Matrix (StateConfiguration r × ColorIndex) (StateConfiguration r × ColorIndex) ℂ :=
  currentMatrix u * ρ * (currentMatrix u).conjTranspose

theorem currentDensity_entry {r : ℕ} (u : Fin r → ℂ) (ρ : StateMatrix r)
    (x y : StateConfiguration r) (a b : ColorIndex) :
    currentDensity u ρ (x,a) (y,b) =
      (currentBlock u a * ρ * (currentBlock u b).conjTranspose) x y := by
  simp only [currentDensity,currentMatrix,Matrix.mul_apply,Matrix.conjTranspose_apply]

theorem currentBlock_kernel {r : ℕ} (u : Fin r → ℂ) (ρ : StateMatrix r) (a b : ColorIndex) :
    currentBlock u a * ρ * (currentBlock u b).conjTranspose =
      block (fun i j => u i*star (u j)) ρ a b := by
  simp only [currentBlock,block,Matrix.conjTranspose_sum,Matrix.conjTranspose_smul,
    localAdjoint_hermitian,Matrix.sum_mul,Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [mul_comm]

theorem currentDensity_posSemidef {r : ℕ} (u : Fin r → ℂ) (ρ : StateMatrix r)
    (hρ : ρ.PosSemidef) : (currentDensity u ρ).PosSemidef :=
  hρ.mul_mul_conjTranspose_same (currentMatrix u)

def inclusiveDensity {r : ℕ} (u v : Fin r → ℂ) (ρ : StateMatrix r) :=
  currentDensity u ρ + currentDensity v ρ

theorem inclusiveDensity_posSemidef {r : ℕ} (u v : Fin r → ℂ) (ρ : StateMatrix r)
    (hρ : ρ.PosSemidef) : (inclusiveDensity u v ρ).PosSemidef :=
  (currentDensity_posSemidef u ρ hρ).add (currentDensity_posSemidef v ρ hρ)

theorem inclusiveDensity_kernel {r : ℕ} (u v : Fin r → ℂ) (ρ : StateMatrix r)
    (x y : StateConfiguration r) (a b : ColorIndex) :
    inclusiveDensity u v ρ (x,a) (y,b) =
      block (fun i j => u i*star (u j)+v i*star (v j)) ρ a b x y := by
  simp only [inclusiveDensity,Matrix.add_apply,currentDensity_entry,currentBlock_kernel,block_add]

theorem inclusiveDensity_real_kernel {r : ℕ} (u v : Fin r → ℂ) (ρ : StateMatrix r)
    (hu : ∀ i, star (u i) = u i) (hv : ∀ i, star (v i) = v i)
    (x y : StateConfiguration r) (a b : ColorIndex) :
    inclusiveDensity u v ρ (x,a) (y,b) =
      block (fun i j => u i*u j+v i*v j) ρ a b x y := by
  rw [inclusiveDensity_kernel]
  simp only [hu,hv]

#print axioms currentBlock_kernel
#print axioms currentDensity_posSemidef
#print axioms inclusiveDensity_posSemidef
#print axioms inclusiveDensity_kernel
#print axioms inclusiveDensity_real_kernel
end Color.InclusiveCurrent
