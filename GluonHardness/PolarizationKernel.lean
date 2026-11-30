import GluonHardness.SoftCurrentKernel

/-! Explicit transverse polarization completeness and temporal-gauge kernel. -/
noncomputable section
namespace Color.PolarizationKernel
open SoftCurrentKernel
open scoped BigOperators

def spatialDot (p q : C4) : ℂ := p 1*q 1+p 2*q 2+p 3*q 3

def projectorKernel (p q v : C4) : ℂ :=
  (spatialDot p q-spatialDot p v*spatialDot q v/(v 0)^2)/(dot p v*dot q v)

theorem temporal_kernel_identity (p q v : C4)
    (hv : v 0 ≠ 0) (hp : dot p v ≠ 0) (hq : dot q v ≠ 0) :
    projectorKernel p q v = -dot p q/(dot p v*dot q v)+
      p 0/(v 0*dot p v)+q 0/(v 0*dot q v)-1/(v 0)^2 := by
  unfold projectorKernel
  field_simp
  simp only [dot,spatialDot]
  ring

def energy (x y : ℂ) : ℂ := 1+x^2+y^2

def spatialDirection (x y : ℂ) : Fin 3 → ℂ := ![2*x,2*y,1-x^2-y^2]

def epsilon1 (x y : ℂ) : Fin 3 → ℂ :=
  ![(1-x^2+y^2)/energy x y,(-2*x*y)/energy x y,(-2*x)/energy x y]

def epsilon2 (x y : ℂ) : Fin 3 → ℂ :=
  ![(-2*x*y)/energy x y,(1+x^2-y^2)/energy x y,(-2*y)/energy x y]

theorem polarization_completeness (x y : ℂ) (h : energy x y ≠ 0) (i j : Fin 3) :
    epsilon1 x y i*epsilon1 x y j+epsilon2 x y i*epsilon2 x y j =
      (if i=j then 1 else 0)-spatialDirection x y i*spatialDirection x y j/(energy x y)^2 := by
  fin_cases i <;> fin_cases j <;>
    simp [epsilon1,epsilon2,spatialDirection] <;> field_simp <;> (try simp only [energy]) <;> ring

theorem polarization1_transverse (x y : ℂ) :
    ∑ i : Fin 3, epsilon1 x y i*spatialDirection x y i = 0 := by
  simp [Fin.sum_univ_succ,epsilon1,spatialDirection]
  ring

theorem polarization2_transverse (x y : ℂ) :
    ∑ i : Fin 3, epsilon2 x y i*spatialDirection x y i = 0 := by
  simp [Fin.sum_univ_succ,epsilon2,spatialDirection]
  ring

theorem energy_real_ne_zero (x y : ℝ) : energy (x : ℂ) (y : ℂ) ≠ 0 := by
  have h : (0 : ℝ) < 1+x^2+y^2 := by positivity
  have hc : energy (x : ℂ) (y : ℂ) = ((1+x^2+y^2 : ℝ) : ℂ) := by simp [energy]
  rw [hc]
  exact_mod_cast ne_of_gt h

#print axioms temporal_kernel_identity
#print axioms polarization_completeness
#print axioms polarization1_transverse
#print axioms polarization2_transverse
#print axioms energy_real_ne_zero

theorem polarization1_norm (x y : ℂ) (h : energy x y ≠ 0) :
    ∑ i : Fin 3, epsilon1 x y i*epsilon1 x y i = 1 := by
  simp [Fin.sum_univ_succ,epsilon1]
  field_simp
  simp only [energy]
  ring

theorem polarization2_norm (x y : ℂ) (h : energy x y ≠ 0) :
    ∑ i : Fin 3, epsilon2 x y i*epsilon2 x y i = 1 := by
  simp [Fin.sum_univ_succ,epsilon2]
  field_simp
  simp only [energy]
  ring

theorem polarizations_orthogonal (x y : ℂ) :
    ∑ i : Fin 3, epsilon1 x y i*epsilon2 x y i = 0 := by
  simp [Fin.sum_univ_succ,epsilon1,epsilon2]
  ring

theorem polarization1_real (x y : ℝ) (i : Fin 3) :
    star (epsilon1 (x : ℂ) (y : ℂ) i) = epsilon1 (x : ℂ) (y : ℂ) i := by
  fin_cases i <;> simp [epsilon1,energy]

theorem polarization2_real (x y : ℝ) (i : Fin 3) :
    star (epsilon2 (x : ℂ) (y : ℂ) i) = epsilon2 (x : ℂ) (y : ℂ) i := by
  fin_cases i <;> simp [epsilon2,energy]

def stereographicDirection (x y : ℂ) : C4 :=
  ![energy x y,2*x,2*y,1-x^2-y^2]

theorem stereographic_chiral (x y : ℂ) :
    stereographicDirection x y = direction (x+Complex.I*y) (x-Complex.I*y) := by
  ext i
  fin_cases i <;> simp [stereographicDirection,direction,energy] <;> ring_nf <;>
    simp only [Complex.I_sq] <;> ring

def spatialCoordinates (p : C4) : Fin 3 → ℂ := ![p 1,p 2,p 3]

/-- Sum over the two explicit real transverse polarization directions. -/
def polarizationNumerator (p q : C4) (x y : ℂ) : ℂ :=
  (∑ i, spatialCoordinates p i*epsilon1 x y i)*(∑ i, spatialCoordinates q i*epsilon1 x y i)+
  (∑ i, spatialCoordinates p i*epsilon2 x y i)*(∑ i, spatialCoordinates q i*epsilon2 x y i)

theorem polarization_numerator_projector (p q : C4) (x y : ℂ) (h : energy x y ≠ 0) :
    polarizationNumerator p q x y = spatialDot p q-
      spatialDot p (stereographicDirection x y)*spatialDot q (stereographicDirection x y)/(energy x y)^2 := by
  simp [polarizationNumerator,Fin.sum_univ_succ,spatialCoordinates,epsilon1,epsilon2,
    spatialDot,stereographicDirection]
  field_simp
  simp only [energy]
  ring

theorem polarization_kernel (p q : C4) (x y : ℂ) (h : energy x y ≠ 0) :
    polarizationNumerator p q x y /
        (dot p (stereographicDirection x y)*dot q (stereographicDirection x y)) =
      projectorKernel p q (stereographicDirection x y) := by
  rw [polarization_numerator_projector p q x y h]
  rfl

#print axioms polarization1_norm
#print axioms polarization2_norm
#print axioms polarizations_orthogonal
#print axioms polarization_kernel

/-- The temporal projector and negative metric kernel give the same actual
color block when total color annihilates both sides of the density. -/
theorem projector_block_metric {r : ℕ} (P : Fin r → C4) (v : C4)
    (hv : v 0 ≠ 0) (hP : ∀ i, dot (P i) v ≠ 0)
    (ρ : DipoleWordBounds.StateMatrix r) (a b : ColorIndex)
    (hL : (∑ i, DipoleWordBounds.localAdjoint i a)*ρ = 0)
    (hR : ρ*(∑ j, DipoleWordBounds.localAdjoint j b) = 0) :
    block (fun i j => projectorKernel (P i) (P j) v) ρ a b =
      block (fun i j => -dot (P i) (P j)/(dot (P i) v*dot (P j) v)) ρ a b := by
  have hk : (fun i j => projectorKernel (P i) (P j) v) =
      (fun i j => (-dot (P i) (P j)/(dot (P i) v*dot (P j) v)+
        ((P i) 0/(v 0*dot (P i) v)-1/(v 0)^2))+(P j) 0/(v 0*dot (P j) v)) := by
    funext i j
    rw [temporal_kernel_identity _ _ _ hv (hP i) (hP j)]
    ring
  rw [hk, block_add, block_add, block_row_zero _ _ _ _ hR, block_column_zero _ _ _ _ hL]
  simp

#print axioms projector_block_metric
end Color.PolarizationKernel
