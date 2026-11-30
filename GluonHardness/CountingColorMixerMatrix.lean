import GluonHardness.CountingColorMixerTransfer
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Algebra.BigOperators.Pi

/-! Matrix entries of the exact mixer projection and residual. -/
namespace CountingColorMixerMatrix
open CountingColorMixerTransfer
open scoped BigOperators
set_option maxHeartbeats 800000

def applyLinear {q : Nat} : Vector q →ₗ[Rat] Vector q where
  toFun := apply
  map_add' f g := funext (apply_add f g)
  map_smul' c f := funext (apply_smul c f)

def projectLinear {q : Nat} : Vector q →ₗ[Rat] Vector q :=
  ((q : Rat)*((q : Rat)-1))⁻¹ • ((applyLinear.comp applyLinear)+applyLinear)

theorem projectLinear_apply {q : Nat} (f : Vector q) (p : Pair q) :
    projectLinear f p = project f p := by
  change ((q : Rat)*((q : Rat)-1))⁻¹ * (apply (apply f) p+apply f p) = _
  rw [square_add]
  rfl

def delta {q : Nat} (r : Pair q) : Vector q := fun x => if x=r then 1 else 0
def projectEntry {q : Nat} (l r : Pair q) : Rat := project (delta r) l
def residualEntry {q : Nat} (l r : Pair q) : Rat := residual (delta r) l

theorem delta_decomposition {q : Nat} (f : Vector q) :
    f = ∑r : Pair q, f r • delta r := by
  funext x
  simp [delta,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_ite]

theorem project_matrix {q : Nat} (f : Vector q) (l : Pair q) :
    project f l = ∑r : Pair q, projectEntry l r*f r := by
  calc
    _ = projectLinear f l := (projectLinear_apply f l).symm
    _ = projectLinear (∑r : Pair q,f r • delta r) l :=
      congrArg (fun g : Vector q => projectLinear g l) (delta_decomposition f)
    _ = _ := by
      simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      simp only [projectLinear_apply,projectEntry,mul_comm]

theorem fullPower_entry {q : Nat} (hq : 2≤q) (l r : Pair q) (k : Nat) (hk : 1≤k) :
    fullPower (2*k) (delta r) l = ((q : Rat)-1)^(4*k)*
      (((q : Rat)-1)^(2*k)*projectEntry l r+residualEntry l r) :=
  fullPower_even hq (delta r) k hk l

theorem both_project_matrix {q : Nat} (K : Pair q → Pair q → Rat) (l r : Pair q) :
    project (fun u => project (K u) r) l =
      ∑uv : Pair q × Pair q, K uv.1 uv.2*projectEntry l uv.1*projectEntry r uv.2 := by
  rw [project_matrix]
  simp_rw [project_matrix,Finset.mul_sum]
  conv_rhs => rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  ring

#print axioms project_matrix
#print axioms both_project_matrix
end CountingColorMixerMatrix
