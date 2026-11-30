import GluonHardness.CurrentAmplitudeDensity
import GluonHardness.PhysicalPolarizationCompleteness
import GluonHardness.MetricCurrentEvolution

/-! Physical transverse polarization contraction and exact metric-current block conversion. -/
noncomputable section
namespace Color.PhysicalCurrentMetric
open FourGluonSeed TreeSoftRecoil TreeAmplitudeModel PhysicalPolarizationCompleteness
open DipoleWordBounds DepolarizationMixing CurrentAmplitudeDensity ColorConservation

abbrev complexVector (p : R4) : SoftCurrentKernel.C4 := fun μ => (p μ : ℂ)

theorem complex_dot (p q : R4) : SoftCurrentKernel.dot (complexVector p) (complexVector q)=(dot p q : ℂ) := by
  simp only [SoftCurrentKernel.dot,complexVector,dot,Complex.ofReal_sub,Complex.ofReal_mul]

theorem time_dot (p : R4) : dot timeVector p=p 0 := by
  simp [timeVector,dot]

def transversePart (q p : R4) : R4 := p-(dot q p/q 0) • timeVector

theorem transversePart_transverse (q p : R4) (hq0 : q 0≠0) : dot q (transversePart q p)=0 := by
  rw [transversePart,dot_sub_right,dot_smul_right,dot_comm q timeVector,time_dot]
  field_simp
  ring

theorem transversePart_pairing (q p s : R4) :
    dot (transversePart q p) (transversePart q s)=dot p s-
      (dot q s/q 0)*p 0-(dot q p/q 0)*s 0+(dot q p/q 0)*(dot q s/q 0) := by
  simp only [transversePart,dot_sub_left,dot_sub_right,dot_smul_left,dot_smul_right,
    time_dot,dot_comm p timeVector]
  norm_num [timeVector]
  ring

theorem polarization_kernel_formula (q p s : R4) (E : Fin 2 → R4)
    (hq : dot q q=0) (hq0 : q 0≠0)
    (hE : ∀ a, dot q (E a)=0) (hEt : ∀ a, E a 0=0)
    (hEE : ∀ a b, dot (E a) (E b)=-(if a=b then 1 else 0))
    (hp : dot p q≠0) (hs : dot s q≠0) :
    (dot p (E 0)/dot p q)*(dot s (E 0)/dot s q)+
      (dot p (E 1)/dot p q)*(dot s (E 1)/dot s q) =
      -dot p s/(dot p q*dot s q)+(p 0/(q 0*dot p q)-1/(q 0)^2)+s 0/(q 0*dot s q) := by
  have hn : q≠0 := by intro h; apply hq0; simp [h]
  have hc := transverse_completeness q E (transversePart q p) (transversePart q s)
    hq hn hE hEE (transversePart_transverse q p hq0) (transversePart_transverse q s hq0)
  have he (P : R4) (a : Fin 2) : dot (transversePart q P) (E a)=dot P (E a) := by
    simp only [transversePart,dot_sub_left,dot_smul_left,time_dot,hEt,mul_zero,sub_zero]
  simp only [Fin.sum_univ_two,he,transversePart_pairing q p s,
    dot_comm q p,dot_comm q s] at hc
  calc
    _ = (dot p (E 0)*dot s (E 0)+dot p (E 1)*dot s (E 1))/(dot p q*dot s q) := by
      field_simp
    _ = _ := by rw [hc]; field_simp; ring

def emitterWeight {r : ℕ} (P : Fin r → R4) (q : R4) (E : Fin 2 → R4) : Fin 2 → Fin r → ℂ :=
  fun b i => (dot (P i) (E b)/dot (P i) q : ℝ)

theorem inclusive_metric_block {r : ℕ} (P : Fin r → R4) (q : R4) (E : Fin 2 → R4)
    (hq : dot q q=0) (hq0 : q 0≠0) (hE : ∀ a, dot q (E a)=0) (hEt : ∀ a, E a 0=0)
    (hEE : ∀ a b, dot (E a) (E b)=-(if a=b then 1 else 0))
    (hP : ∀ i, dot (P i) q≠0) (ρ : StateMatrix r) (a b : ColorIndex)
    (hL : totalCharge r a*ρ=0) (hR : ρ*totalCharge r b=0)
    (x y : StateConfiguration r) :
    InclusiveCurrent.inclusiveDensity (emitterWeight P q E 0) (emitterWeight P q E 1) ρ (x,a) (y,b)=
      SoftCurrentKernel.block (fun i j =>
        -SoftCurrentKernel.dot (complexVector (P i)) (complexVector (P j)) /
          (SoftCurrentKernel.dot (complexVector (P i)) (complexVector q)*
           SoftCurrentKernel.dot (complexVector (P j)) (complexVector q))) ρ a b x y := by
  rw [InclusiveCurrent.inclusiveDensity_real_kernel (emitterWeight P q E 0) (emitterWeight P q E 1) ρ
    (by intro i; simp [emitterWeight]) (by intro i; simp [emitterWeight]) x y a b]
  have hk : (fun i j => emitterWeight P q E 0 i*emitterWeight P q E 0 j+
      emitterWeight P q E 1 i*emitterWeight P q E 1 j)=
    (fun i j => (-SoftCurrentKernel.dot (complexVector (P i)) (complexVector (P j)) /
      (SoftCurrentKernel.dot (complexVector (P i)) (complexVector q)*
       SoftCurrentKernel.dot (complexVector (P j)) (complexVector q))+
      ((P i 0/(q 0*dot (P i) q)-1/(q 0)^2 : ℝ) : ℂ))+
      ((P j 0/(q 0*dot (P j) q) : ℝ) : ℂ)) := by
    funext i j
    simp only [emitterWeight,complex_dot]
    exact_mod_cast polarization_kernel_formula q (P i) (P j) E hq hq0 hE hEt hEE (hP i) (hP j)
  rw [hk,SoftCurrentKernel.block_add,SoftCurrentKernel.block_add,
    SoftCurrentKernel.block_row_zero _ _ _ _ hR,SoftCurrentKernel.block_column_zero _ _ _ _ hL]
  simp

theorem complex_dot_smul_left (p q : SoftCurrentKernel.C4) (a : ℂ) :
    SoftCurrentKernel.dot (a • p) q=a*SoftCurrentKernel.dot p q := by
  simp only [SoftCurrentKernel.dot,Pi.smul_apply,smul_eq_mul]
  ring

theorem complex_dot_smul_right (p q : SoftCurrentKernel.C4) (a : ℂ) :
    SoftCurrentKernel.dot p (a • q)=a*SoftCurrentKernel.dot p q := by
  simp only [SoftCurrentKernel.dot,Pi.smul_apply,smul_eq_mul]
  ring

theorem scaled_metric_kernel (p s q : SoftCurrentKernel.C4) (a b : ℂ) (ha : a≠0) (hb : b≠0) :
    -SoftCurrentKernel.dot (a • p) (b • s)/
      (SoftCurrentKernel.dot (a • p) q*SoftCurrentKernel.dot (b • s) q)=
      -SoftCurrentKernel.dot p s/(SoftCurrentKernel.dot p q*SoftCurrentKernel.dot s q) := by
  rw [complex_dot_smul_left,complex_dot_smul_right,complex_dot_smul_left,complex_dot_smul_left]
  have hn : -(a*(b*SoftCurrentKernel.dot p s))=(a*b)*(-SoftCurrentKernel.dot p s) := by ring
  have hd : (a*SoftCurrentKernel.dot p q)*(b*SoftCurrentKernel.dot s q)=
      (a*b)*(SoftCurrentKernel.dot p q*SoftCurrentKernel.dot s q) := by ring
  rw [hn,hd,mul_div_mul_left _ _ (mul_ne_zero ha hb)]

theorem retainedInclusive_eq_metric {r : ℕ} (P : Fin r → R4) (q : R4) (E : Fin 2 → R4)
    (hq : dot q q=0) (hq0 : q 0≠0) (hE : ∀ a, dot q (E a)=0) (hEt : ∀ a, E a 0=0)
    (hEE : ∀ a b, dot (E a) (E b)=-(if a=b then 1 else 0))
    (hP : ∀ i, dot (P i) q≠0) (ρ : StateMatrix r)
    (hρ : ∀ b, totalCharge r b*ρ=0 ∧ ρ*totalCharge r b=0)
    (Z W : Fin r → ℂ) (z w : ℂ) (scale : Fin r → ℂ) (hs : ∀ i,scale i≠0)
    (hdir : ∀ i, complexVector (P i)=scale i • SoftCurrentKernel.direction (Z i) (W i))
    (hqdir : complexVector q=SoftCurrentKernel.direction z w) :
    retainedInclusive (emitterWeight P q E) ρ=MetricCurrentEvolution.retainedMetric Z W z w ρ := by
  ext x y
  unfold retainedInclusive
  rw [Matrix.submatrix_apply,inclusive_metric_block P q E hq hq0 hE hEt hEE hP ρ _ _
    (hρ _).1 (hρ _).2]
  change SoftCurrentKernel.block _ ρ _ _ _ _=SoftCurrentKernel.block _ ρ _ _ _ _
  congr 5
  funext i j
  rw [hdir i,hdir j,hqdir,scaled_metric_kernel _ _ _ _ _ (hs i) (hs j)]
  rfl

#print axioms polarization_kernel_formula
#print axioms inclusive_metric_block
#print axioms retainedInclusive_eq_metric
end Color.PhysicalCurrentMetric
