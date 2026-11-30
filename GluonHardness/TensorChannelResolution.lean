import GluonHardness.OrthogonalSpectralEnergy
import GluonHardness.CollectiveSplitCompression

/-! Simultaneous spectral resolution of the concrete tensor-product
channel at any number of sites. -/
noncomputable section
namespace Color.TensorChannelResolution
open OrthogonalSpectralEnergy Depolarization DepolarizationMixing GadgetPowers RepeatedPairMoments
open Finset Matrix
open scoped Matrix
abbrev Modes (r : ℕ) := Fin r → Fin 5
def tensor {r : ℕ} (A : Fin r → Pair) : Mat (Configuration r) :=
  Matrix.of (fun x y => ∏ s,A s (x s) (y s))
def P {r : ℕ} (j : Modes r) := tensor (fun s => Q (j s))

private theorem tensor_mul {r : ℕ} (A B : Fin r → Pair) :
    tensor A*tensor B=tensor (fun s => A s*B s) := by
  ext x y
  simp only [tensor,Matrix.of_apply,Matrix.mul_apply]
  simp_rw [←prod_mul_distrib]
  exact (Fintype.prod_sum (fun (s : Fin r) (z : PairIndex) => A s (x s) z*B s z (y s))).symm

theorem complete (r : ℕ) : (∑ j : Modes r,P j)=1 := by
  ext x y
  simp only [P,tensor,Matrix.sum_apply,Matrix.of_apply]
  rw [←Fintype.prod_sum (fun (s : Fin r) (j : Fin 5) => Q j (x s) (y s))]
  have he (s : Fin r) : (∑ j,Q j (x s) (y s))=(1:Pair) (x s) (y s) := by
    rw [←Matrix.sum_apply,SplitPairSignatures.Q_sum]
  simp only [he,Matrix.one_apply]
  by_cases h : x=y
  · simp [h]
  · obtain ⟨s,hn⟩ := Function.ne_iff.mp h
    rw [ite_eq_right h]
    exact prod_eq_zero (mem_univ s) (ite_eq_right hn)

theorem resolution (r : ℕ) : Resolution (P (r:=r)) where
  complete := complete r
  herm j := by
    ext x y
    simp only [Matrix.conjTranspose_apply,P,tensor,Matrix.of_apply,star_prod]
    apply prod_congr rfl
    intro s _
    exact congrFun (congrFun (CollectiveSplitCompression.projector_hermitian (j s)).eq (x s)) (y s)
  orth i j := by
    unfold P
    rw [tensor_mul]
    by_cases h : i=j
    · subst j; simp only [Q_mul,if_true,ite_eq_left rfl]
    · rw [ite_eq_right h]
      obtain ⟨s,hs⟩ := Function.ne_iff.mp h
      ext x y
      exact prod_eq_zero (mem_univ s) (by change (Q (i s)*Q (j s)) (x s) (y s)=0; rw [Q_mul,ite_eq_right hs]; rfl)

def eig {r : ℕ} (k : ℕ) (j : Modes r) : ℝ := ∏ s,(phiEigenvalue (j s))^k
def damped {r : ℕ} (k : ℕ) (j : Modes r) : ℝ := if j=0 then 0 else eig k j

theorem eigen_bound {r : ℕ} (k : ℕ) (j : Modes r) : |damped k j|≤(1/2:ℝ)^k := by
  unfold damped
  split
  · simp
  next h =>
    obtain ⟨s,hs⟩ := Function.ne_iff.mp h
    change j s≠0 at hs
    rw [eig,Finset.abs_prod,←Finset.mul_prod_erase _ _ (mem_univ s)]
    have hsmall : ∏ t ∈ univ.erase s,|phiEigenvalue (j t)^k| ≤ 1 := by
      apply Finset.prod_le_one₀ (fun _ _ => abs_nonneg _)
      intro t _
      by_cases ht : j t=0
      · simp [ht,phiEigenvalue]
      · rw [abs_pow]
        exact pow_le_one₀ (abs_nonneg _) ((nonSinglet_eigenvalue_bound _ ht).trans (by norm_num))
    rw [abs_pow]
    exact (mul_le_of_le_one_right (by positivity) hsmall).trans
      (pow_le_pow_left₀ (abs_nonneg _) (nonSinglet_eigenvalue_bound _ hs) k)

theorem eigen_kernel (r k : ℕ) (x y : Configuration r) :
    weighted P (eig (r:=r) k) x y=(tensorPowerKernel r k x y:ℂ) := by
  simp only [weighted,P,tensor,eig,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    Complex.ofReal_prod,Matrix.of_apply,←prod_mul_distrib,←Fintype.prod_sum]
  unfold tensorPowerKernel
  push_cast
  rw [←Fintype.prod_sum (fun (s : Fin r) (j : Fin 5) => (phiEigenvalue j:ℂ)^k * Q j (x s) (y s))]
  apply prod_congr rfl
  intro s _
  rw [phiMatrix_power]
  simp [Q,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]

theorem damped_kernel (r k : ℕ) (x y : Configuration r) :
    weighted P (damped (r:=r) k) x y=(tensorPowerKernel r k x y:ℂ)-(tensorLimitKernel r x y:ℂ) := by
  have hz : eig k (0:Modes r)=1 := by simp [eig,show phiEigenvalue 0=1 from rfl]
  rw [←eigen_kernel]
  unfold weighted damped
  rw [←Finset.add_sum_erase _ _ (mem_univ (0:Modes r)),←Finset.add_sum_erase _ (fun j => (eig k j:ℂ) • P j) (mem_univ 0)]
  simp only [ite_true,ite_eq_left rfl,Complex.ofReal_zero,zero_smul,zero_add,hz,Complex.ofReal_one,one_smul,
    Matrix.add_apply,Matrix.zero_apply,zero_add]
  have he : (P (0:Modes r)) x y=(tensorLimitKernel r x y:ℂ) := by simp [P,Q,tensor,tensorLimitKernel]
  rw [he,add_sub_cancel_left]
  apply congrArg (fun A : Mat (Configuration r) => A x y)
  apply sum_congr rfl
  intro j hj
  rw [ite_eq_right (mem_erase.mp hj).1]

theorem action_bound (r k : ℕ) (x : Configuration r → ℂ) :
    energy (tensorPowerAction r k x-tensorLimitAction r x)≤((1/2:ℝ)^k)^2*energy x := by
  have he : tensorPowerAction r k x-tensorLimitAction r x = weighted P (damped k) *ᵥ x := by
    funext i
    simp only [Pi.sub_apply,tensorPowerAction,tensorLimitAction,Matrix.mulVec,dotProduct,damped_kernel,sub_mul,
      Finset.sum_sub_distrib]
  rw [he]
  exact spectral_bound (resolution r) _ _ _ (eigen_bound k)

end Color.TensorChannelResolution
