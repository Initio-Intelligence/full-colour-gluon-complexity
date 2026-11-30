import GluonHardness.SeedMassExact
import GluonHardness.RealNullSpinors

/-! Four-leg Gram entries and the explicit ordered MHV spinors of the
interference example. The kinematic convention here places the beams on z. -/
noncomputable section
namespace Color.FourGluonInterference
open FourGluonSeed DepolarizationMixing SeedMassExact RealNullSpinors SpinorEikonal
open scoped BigOperators

def cs (c : StateConfiguration 4) : ℝ := colorFactor c 0 1 2 3
def ct (c : StateConfiguration 4) : ℝ := colorFactor c 0 2 1 3

private def pair (a b c d : ColorIndex) : ZRoot3 :=
  sum8 (fun e => ZRoot3.mul (G a b e) (G c d e))

private def basis (t : Bool) (a b c d : ColorIndex) : ZRoot3 :=
  if t then pair a c b d else pair a b c d

private def row (s t : Bool) (a : ColorIndex) : ZRoot3 :=
  sum8 fun b => sum8 fun c => sum8 fun d =>
    ZRoot3.mul (basis s a b c d) (basis t a b c d)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gram_rows : ∀ (s t : Bool) (a : ColorIndex),
    row s t a = if s = t then (144,0) else (72,0) := by decide +kernel

private theorem basis_value (t : Bool) (c : StateConfiguration 4) :
    interpret (basis t (c 0) (c 1) (c 2) (c 3)) = 4*(if t then ct c else cs c) := by
  cases t <;> simp [basis, pair, ct, cs, colorFactor, structureConstant,
    interpret_sum8_finset, interpret_mul, div_mul_div_comm, ← Finset.sum_div] <;> ring

theorem gram (s t : Bool) : (∑ c : StateConfiguration 4,
    (if s then ct c else cs c)*(if t then ct c else cs c)) =
    if s=t then 72 else 36 := by
  have hrow (a : ColorIndex) := congrArg interpret (gram_rows s t a)
  simp only [row, interpret_sum8_finset, interpret_mul] at hrow
  have h : (∑ c : StateConfiguration 4, interpret (basis s (c 0) (c 1) (c 2) (c 3)) *
      interpret (basis t (c 0) (c 1) (c 2) (c 3))) =
      if s=t then (1152 : ℝ) else 576 := by
    rw [sum_config (fun a b c d => interpret (basis s a b c d)*interpret (basis t a b c d))]
    simp only [hrow]
    split_ifs <;> norm_num [interpret, ColorIndex]
  simp_rw [basis_value] at h
  have he (x y : ℝ) : 4*x*(4*y)=16*(x*y) := by ring
  simp_rw [he, ← Finset.mul_sum] at h
  split_ifs at h ⊢ <;> linarith

/-- Paired with the identical dotted spinors in the crossed planar convention. -/
def spinors : Fin 4 → Spinor :=
  ![![Complex.I*(Real.sqrt 2 : ℝ),0], ![0,Complex.I*(Real.sqrt 2 : ℝ)],
    ![1,1], ![1,-1]]

def momenta : Fin 4 → R4 :=
  ![![-1,0,0,-1], ![-1,0,0,1], ![1,1,0,0], ![1,-1,0,0]]

theorem physical_witness :
    (∀ i, dot (momenta i) (momenta i)=0 ∧ momenta i ≠ 0) ∧
    (∑ i, momenta i)=0 ∧
    (∀ j : Fin 4, j ≠ 0 → dot (momenta 0+momenta j) (momenta 0+momenta j) =
        if j=1 then 4 else -2) ∧
    (∀ i : Fin 4, (momenta i 0 < 0 ↔ i=0 ∨ i=1)) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    constructor
    · fin_cases i <;> norm_num [dot,momenta,Matrix.cons_val_two,Matrix.cons_val_three]
    · intro h
      have hh := congrFun h 0
      fin_cases i <;> norm_num [momenta] at hh
  · funext μ
    fin_cases μ <;> norm_num [momenta,Fin.sum_univ_succ]
  · intro j hj
    fin_cases j <;> norm_num [dot,momenta,Matrix.cons_val_two,Matrix.cons_val_three] at *
  · intro i
    fin_cases i <;> norm_num [momenta, Matrix.cons_val_two, Matrix.cons_val_three]

theorem spinor_momentum (i : Fin 4) :
    momenta i = (if i=0 ∨ i=1 then (-1 : ℝ) else 1) • momentumOf (spinors i) := by
  have hs := Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  funext k
  fin_cases i <;> fin_cases k <;>
    norm_num [spinors, momenta, momentumOf, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
      Matrix.cons_val_two, Matrix.cons_val_three, hs]

def ordered (i j : Fin 4) : ℂ :=
  Complex.I * (bracket (spinors 0) (spinors 1))^4 /
    (bracket (spinors 0) (spinors i) * bracket (spinors i) (spinors j) *
     bracket (spinors j) (spinors 3) * bracket (spinors 3) (spinors 0))

theorem ordered_values : ordered 1 2 = 2*Complex.I ∧ ordered 2 1 = -4*Complex.I := by
  have h : ((Real.sqrt 2 : ℝ) : ℂ)^2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hn : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)
  have h4 : ((Real.sqrt 2 : ℝ) : ℂ)^4 = 4 := by rw [show 4 = 2*2 by decide, pow_mul, h]; norm_num
  constructor <;> norm_num [ordered,bracket,spinors,Matrix.cons_val_two,Matrix.cons_val_three] <;>
    field_simp <;> ring_nf <;> norm_num [Complex.I_sq, Complex.I_pow_three, Complex.I_pow_four, h, h4]

theorem color_sum (A B : ℂ) :
    ∑ c, Complex.normSq ((cs c : ℂ)*A + (ct c : ℂ)*B) =
      72*(Complex.normSq A + Complex.normSq B) + 72*(A * star B).re := by
  have term (c : StateConfiguration 4) :
      Complex.normSq ((cs c : ℂ)*A + (ct c : ℂ)*B) =
      cs c * cs c * Complex.normSq A + ct c * ct c * Complex.normSq B +
        cs c * ct c * (2*(A * star B).re) := by
    simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.star_def]
    ring
  simp_rw [term, Finset.sum_add_distrib, ← Finset.sum_mul]
  have ss : ∑ c, cs c * cs c = 72 := by simpa using gram false false
  have tt : ∑ c, ct c * ct c = 72 := by simpa using gram true true
  have st : ∑ c, cs c * ct c = 36 := by simpa using gram false true
  rw [ss,tt,st]
  ring

theorem example_interference :
    (72*(Complex.normSq (ordered 1 2) + Complex.normSq (ordered 2 1)) = 1440) ∧
    (72*(ordered 1 2 * star (ordered 2 1)).re = -576) ∧
    (∑ c, Complex.normSq ((cs c : ℂ)*ordered 1 2 + (ct c : ℂ)*ordered 2 1) = 864) := by
  rw [color_sum, ordered_values.1, ordered_values.2]
  norm_num [Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.normSq_apply]

#print axioms color_sum
#print axioms example_interference
#print axioms gram
#print axioms physical_witness
#print axioms spinor_momentum
#print axioms ordered_values
end Color.FourGluonInterference
