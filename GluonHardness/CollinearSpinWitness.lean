import GluonHardness.TreeVertexBounds
import Mathlib.Analysis.Complex.Basic

/-! Equal-energy two-daughter collinear limit, using the literal tree cubic
current and transverse normalized daughter polarizations. -/
noncomputable section
namespace Color.CollinearSpinWitness
open FourGluonSeed TreeAmplitudeModel Filter
open scoped Topology Matrix
def energy (t : ℝ) := 1+t^2
def longitudinal (t : ℝ) := 1-t^2

def momentum (t : ℝ) (s : Fin 2) : R4 :=
  ![energy t,if s=0 then 2*t else -2*t,0,longitudinal t]

def pol (t : ℝ) (s a : Fin 2) : R4 :=
  if a=0 then ![0,longitudinal t/energy t,0,(if s=0 then -2*t else 2*t)/energy t]
  else ![0,0,1,0]

theorem physical (t : ℝ) (s a b : Fin 2) :
    0 < momentum t s 0 ∧ dot (momentum t s) (momentum t s)=0 ∧
    dot (momentum t s) (pol t s a)=0 ∧
    dot (pol t s a) (pol t s b) = -(if a=b then 1 else 0) := by
  have he : 1+t^2≠0 := by positivity
  fin_cases s <;> fin_cases a <;> fin_cases b <;>
    simp [momentum,pol,dot,energy,longitudinal] <;> constructor <;>
    first | positivity | (field_simp <;> ring) | (constructor <;> field_simp <;> ring)
  all_goals simp_all

theorem parent_invariant (t : ℝ) :
    dot (momentum t 0 + momentum t 1) (momentum t 0 + momentum t 1)=16*t^2 := by
  simp [dot,momentum,energy,longitudinal]; ring

/-- Coefficients along the two transverse parent axes, with the overall
color tensor factored out. -/
def numerator (t : ℝ) (a b h : Fin 2) : ℝ :=
  cubicCurrent (momentum t 0) (momentum t 1) (-(momentum t 0+momentum t 1))
    (pol t 0 a) (pol t 1 b) (if h=0 then 1 else 2)

def reduced (t : ℝ) (a b h : Fin 2) : ℝ :=
  if h=0 then
    if a=0 ∧ b=0 then (16*t^2+12*(longitudinal t)^2)/(energy t)^2
    else if a=1 ∧ b=1 then -4 else 0
  else if a≠b then 8*longitudinal t/energy t else 0

theorem numerator_factor (t : ℝ) (a b h : Fin 2) :
    numerator t a b h=t*reduced t a b h := by
  have he : 1+t^2≠0 := by positivity
  fin_cases a <;> fin_cases b <;> fin_cases h <;>
    simp [numerator,reduced,cubicCurrent,dot,pol,momentum,energy,longitudinal] <;> field_simp <;> ring

def spin (t : ℝ) (i j : Fin 2) : ℝ :=
  ∑ a : Fin 2,∑ b : Fin 2, reduced t a b i * reduced t a b j

theorem inclusive_factor (t : ℝ) (i j : Fin 2) :
    (∑ a : Fin 2,∑ b : Fin 2, numerator t a b i*numerator t a b j) = t^2 * spin t i j := by
  unfold spin
  simp only [numerator_factor,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _; ring

theorem leading (i j : Fin 2) : spin 0 i j = (32:ℝ)*(Matrix.diagonal ![5,4] i j) := by
  fin_cases i <;> fin_cases j <;> norm_num [spin,reduced,energy,longitudinal,Fin.sum_univ_two,Matrix.diagonal_apply]

theorem collinear_limit (i j : Fin 2) :
    Tendsto (fun t => spin t i j) (𝓝 (0:ℝ)) (𝓝 (32*Matrix.diagonal ![5,4] i j)) := by
  rw [←leading]
  have hr (a b s : Fin 2) : Continuous (fun t => reduced t a b s) := by
    unfold reduced energy longitudinal
    split <;> split <;> try split
    all_goals fun_prop (disch := first | positivity | (intro t; positivity))
  exact (continuous_finsetSum _ (fun a _ => continuous_finsetSum _ (fun b _ =>
    (hr a b i).mul (hr a b j)))).continuousAt

theorem illustration :
    (![1,1] : Fin 2 → ℝ) ⬝ᵥ (Matrix.diagonal ![5,4] *ᵥ ![4,-5]) = 0 ∧
    (![1,1] : Fin 2 → ℝ) ⬝ᵥ ![4,-5] = -1 := by
  norm_num [Matrix.mulVec,dotProduct,Matrix.diagonal_apply,Fin.sum_univ_two]

end Color.CollinearSpinWitness
