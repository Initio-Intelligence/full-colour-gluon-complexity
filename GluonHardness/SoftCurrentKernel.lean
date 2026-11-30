import GluonHardness.DipoleDuality

/-! Algebraic chiral form of the inclusive soft-current kernel.
This does not assert a soft factorization theorem for scattering amplitudes. -/
noncomputable section
namespace Color.SoftCurrentKernel
open DipoleWordBounds
open scoped BigOperators

abbrev C4 := Fin 4 → ℂ

def dot (p q : C4) : ℂ := p 0*q 0-p 1*q 1-p 2*q 2-p 3*q 3

def direction (z w : ℂ) : C4 := ![1+z*w,z+w,-Complex.I*(z-w),1-z*w]

theorem direction_dot (z w z' w' : ℂ) :
    dot (direction z w) (direction z' w') = 2*(z-z')*(w-w') := by
  simp [dot,direction]
  ring_nf
  simp only [Complex.I_sq]
  ring

theorem direction_null (z w : ℂ) : dot (direction z w) (direction z w) = 0 := by
  rw [direction_dot]
  ring

/-- The metric eikonal kernel, excluding the coupling. -/
def kernel (zi wi zj wj z w : ℂ) : ℂ :=
  -dot (direction zi wi) (direction zj wj) /
    (dot (direction zi wi) (direction z w) * dot (direction zj wj) (direction z w))

theorem kernel_partial_fractions (zi wi zj wj z w : ℂ)
    (hi : z-zi ≠ 0) (hj : z-zj ≠ 0) (hwi : w-wi ≠ 0) (hwj : w-wj ≠ 0) :
    kernel zi wi zj wj z w =
      -(1/2 : ℂ)*(1/(z-zi)-1/(z-zj))*(1/(w-wi)-1/(w-wj)) := by
  unfold kernel
  simp only [direction_dot]
  have hzi : zi-z ≠ 0 := sub_ne_zero.mpr (fun h => hi (sub_eq_zero.mpr h.symm))
  have hzj : zj-z ≠ 0 := sub_ne_zero.mpr (fun h => hj (sub_eq_zero.mpr h.symm))
  have hwii : wi-w ≠ 0 := sub_ne_zero.mpr (fun h => hwi (sub_eq_zero.mpr h.symm))
  have hwjj : wj-w ≠ 0 := sub_ne_zero.mpr (fun h => hwj (sub_eq_zero.mpr h.symm))
  field_simp
  ring

/-- Actual retained-color emission block for any scalar emitter kernel. -/
def block {r : ℕ} (K : Fin r → Fin r → ℂ) (ρ : StateMatrix r)
    (a b : ColorIndex) : StateMatrix r :=
  ∑ i, ∑ j, K i j • (localAdjoint i a * ρ * localAdjoint j b)

theorem block_add {r : ℕ} (K L : Fin r → Fin r → ℂ) (ρ : StateMatrix r) (a b : ColorIndex) :
    block (fun i j => K i j + L i j) ρ a b = block K ρ a b + block L ρ a b := by
  simp [block, add_smul, Finset.sum_add_distrib]

theorem block_smul {r : ℕ} (c : ℂ) (K : Fin r → Fin r → ℂ) (ρ : StateMatrix r) (a b : ColorIndex) :
    block (fun i j => c*K i j) ρ a b = c • block K ρ a b := by
  simp [block, mul_smul, Finset.smul_sum]

#print axioms direction_dot
#print axioms kernel_partial_fractions

theorem block_row_zero {r : ℕ} (u : Fin r → ℂ) (ρ : StateMatrix r) (a b : ColorIndex)
    (hR : ρ * (∑ j, localAdjoint j b) = 0) :
    block (fun i _ => u i) ρ a b = 0 := by
  unfold block
  apply Finset.sum_eq_zero
  intro i _
  rw [← Finset.smul_sum, ← Matrix.mul_sum, Matrix.mul_assoc, hR, Matrix.mul_zero, smul_zero]

theorem block_column_zero {r : ℕ} (u : Fin r → ℂ) (ρ : StateMatrix r) (a b : ColorIndex)
    (hL : (∑ i, localAdjoint i a) * ρ = 0) :
    block (fun _ j => u j) ρ a b = 0 := by
  unfold block
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  rw [← Finset.smul_sum, ← Matrix.sum_mul, ← Matrix.sum_mul, hL, Matrix.zero_mul, smul_zero]

/-- Gauge row/column terms vanish on an actual color-conserving density block. -/
theorem block_difference_kernel {r : ℕ} (A B : Fin r → ℂ) (ρ : StateMatrix r) (a b : ColorIndex)
    (hL : (∑ i, localAdjoint i a) * ρ = 0)
    (hR : ρ * (∑ j, localAdjoint j b) = 0) :
    block (fun i j => -(1/2 : ℂ)*(A i-A j)*(B i-B j)) ρ a b =
      (1/2 : ℂ) • block (fun i j => A i*B j+B i*A j) ρ a b := by
  have hk : (fun i j => -(1/2 : ℂ)*(A i-A j)*(B i-B j)) =
      (fun i j => (1/2 : ℂ)*((A i*B j+B i*A j)+ (-(A i*B i))+ (-(A j*B j)))) := by
    funext i j
    ring
  rw [hk, block_smul, block_add, block_add, block_row_zero _ _ _ _ hR,
    block_column_zero _ _ _ _ hL]
  simp

/-- Exact rational chiral form of the actual metric-kernel color block.
Color conservation is explicit; no amplitude factorization is asserted. -/
theorem chiral_block {r : ℕ} (Z W : Fin r → ℂ) (z w : ℂ) (ρ : StateMatrix r)
    (a b : ColorIndex) (hZ : ∀ i, z-Z i ≠ 0) (hW : ∀ i, w-W i ≠ 0)
    (hL : (∑ i, localAdjoint i a) * ρ = 0)
    (hR : ρ * (∑ j, localAdjoint j b) = 0) :
    block (fun i j => kernel (Z i) (W i) (Z j) (W j) z w) ρ a b =
      (1/2 : ℂ) • block (fun i j =>
        (1/(z-Z i))*(1/(w-W j))+(1/(w-W i))*(1/(z-Z j))) ρ a b := by
  have hk : (fun i j => kernel (Z i) (W i) (Z j) (W j) z w) =
      (fun i j => -(1/2 : ℂ)*((1/(z-Z i))-(1/(z-Z j)))*((1/(w-W i))-(1/(w-W j)))) := by
    funext i j
    exact kernel_partial_fractions _ _ _ _ _ _ (hZ i) (hZ j) (hW i) (hW j)
  rw [hk]
  exact block_difference_kernel _ _ _ _ _ hL hR

#print axioms block_difference_kernel
#print axioms chiral_block
end Color.SoftCurrentKernel
