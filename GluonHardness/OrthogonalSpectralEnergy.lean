import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic

/-! Euclidean energy of a matrix expressed in a finite family of
mutually orthogonal Hermitian projectors. -/
noncomputable section
namespace OrthogonalSpectralEnergy
open Matrix Finset
open scoped Matrix ComplexOrder
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
abbrev Mat (I : Type*) := Matrix I I ℂ
def energy (x : I → ℂ) : ℝ := ∑ i,Complex.normSq (x i)
def quadratic (A : Mat I) (x : I → ℂ) := (star x ⬝ᵥ (A *ᵥ x)).re
def weighted (P : J → Mat I) (w : J → ℝ) : Mat I := ∑ j,(w j:ℂ) • P j

theorem energy_nonneg (x : I → ℂ) : 0≤energy x := sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem energy_dot (x : I → ℂ) : energy x=(star x ⬝ᵥ x).re := by
  simp [energy,dotProduct,Complex.mul_re,Complex.normSq_apply]

theorem energy_image (A : Mat I) (x : I → ℂ) :
    energy (A *ᵥ x)=quadratic (A.conjTranspose*A) x := by
  rw [energy_dot,quadratic,star_mulVec,dotProduct_mulVec,dotProduct_mulVec,vecMul_vecMul]

theorem quadratic_weighted (P : J → Mat I) (w : J → ℝ) (x : I → ℂ) :
    quadratic (weighted P w) x=∑ j,w j*quadratic (P j) x := by
  simp [quadratic,weighted,sum_mulVec,Matrix.smul_mulVec,dotProduct_sum,dotProduct_smul,
    Complex.re_sum,Complex.mul_re]

structure Resolution (P : J → Mat I) : Prop where
  herm : ∀ j,(P j).IsHermitian
  orth : ∀ i j,P i*P j=if i=j then P i else 0
  complete : (∑ j,P j)=1

theorem weighted_mul {P : J → Mat I} (h : Resolution P) (u v : J → ℝ) :
    weighted P u*weighted P v=weighted P (fun i => u i*v i) := by
  classical
  simp only [weighted,Matrix.sum_mul,Matrix.mul_sum,smul_mul_assoc,mul_smul_comm,smul_smul,h.orth,
    smul_ite,smul_zero,Finset.sum_ite_eq,mem_univ,ite_true,Complex.ofReal_mul]
  simp only [Finset.sum_ite_eq',mem_univ,ite_true,smul_smul]
  apply sum_congr rfl
  intro j _
  rw [mul_comm]

theorem weighted_herm {P : J → Mat I} (h : Resolution P) (w : J → ℝ) : (weighted P w).IsHermitian := by
  simp only [Matrix.IsHermitian,weighted,Matrix.conjTranspose_sum,Matrix.conjTranspose_smul,
    Complex.star_def,Complex.conj_ofReal,fun j => (h.herm j).eq]

theorem spectral_energy {P : J → Mat I} (h : Resolution P) (w : J → ℝ) (x : I → ℂ) :
    energy ((weighted P w) *ᵥ x)=∑ j,w j^2*energy (P j *ᵥ x) := by
  rw [energy_image,(weighted_herm h w).eq,weighted_mul h,quadratic_weighted]
  apply sum_congr rfl
  intro j _
  rw [energy_image,(h.herm j).eq,h.orth,ite_eq_left rfl,pow_two]

theorem spectral_bound {P : J → Mat I} (h : Resolution P) (w : J → ℝ) (x : I → ℂ)
    (B : ℝ) (hw : ∀ i,|w i|≤B) :
    energy ((weighted P w) *ᵥ x) ≤ B^2*energy x := by
  have hdecomp := spectral_energy h (fun _ => 1) x
  simp [weighted,h.complete] at hdecomp
  rw [spectral_energy h, hdecomp,Finset.mul_sum]
  apply sum_le_sum
  intro j _
  have he := mul_self_le_mul_self (abs_nonneg (w j)) (hw j)
  rw [←sq, sq_abs,←sq] at he
  exact mul_le_mul_of_nonneg_right he (energy_nonneg _)

end OrthogonalSpectralEnergy
