import GluonHardness.TreeSoftHomogeneity

/-! Fixed-dimensional expansions of the actual color-dressed vertices. Each cubic
summand factors across its two child currents; the quartic coefficients are constants. -/
noncomputable section
namespace Color.SeparableTreeVertices
open FourGluonSeed TreeAmplitudeModel TreeCurrentRecursion TreeSoftHomogeneity

abbrev Component := ColorIndex × Fin 4
def coord (B : Current) (u : Component) : ℝ := B u.1 u.2
def atom (u : Component) : Current := fun b ν => if u=(b,ν) then 1 else 0

theorem resolve (B : Current) : (∑ i : Component, coord B i • atom i) = B := by
  funext b ν
  simp [coord,atom,Finset.sum_apply]

theorem momentum_split (p q : R4) (B C : Current) :
    joinTwo p q B C = joinTwo p 0 B C + joinTwo 0 q B C := by
  funext a μ
  simp only [joinTwo, Pi.add_apply, Finset.sum_apply, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  simp only [cubicVertex,cubicCurrent,dot,Pi.smul_apply,Pi.add_apply,Pi.sub_apply,
    Pi.neg_apply,Pi.zero_apply,smul_eq_mul]
  ring

def leftWeight (out i j : Component) (p : R4) : ℝ :=
  coord (joinTwo p 0 (atom i) (atom j)) out

def rightWeight (out i j : Component) (q : R4) : ℝ :=
  coord (joinTwo 0 q (atom i) (atom j)) out

def contact (out i j k : Component) : ℝ := coord (joinThree (atom i) (atom j) (atom k)) out

theorem cubic (out : Component) (p q : R4) (B C : Current) :
    coord (joinTwo p q B C) out =
      ∑ i : Component, ∑ j : Component,
        ((leftWeight out i j p * coord B i) * coord C j +
          coord B i * (rightWeight out i j q * coord C j)) := by
  conv_lhs => rw [← resolve B, ← resolve C, joinTwo_sum_sum]
  simp only [coord,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have h := joinTwo_scale p q (atom i) (atom j) 1 (coord B i) (coord C j)
  simp only [one_smul,one_mul,coord] at h
  rw [h,momentum_split p q (atom i) (atom j)]
  simp only [coord,leftWeight,rightWeight,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
  ring

theorem quartic (out : Component) (B C D : Current) :
    coord (joinThree B C D) out =
      ∑ i : Component, ∑ j : Component, ∑ k : Component,
        contact out i j k * (coord B i * coord C j * coord D k) := by
  conv_lhs => rw [← resolve B, ← resolve C, ← resolve D, joinThree_sum_sum_sum]
  simp only [coord,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  rw [joinThree_scale]
  simp only [contact,coord,Pi.smul_apply,smul_eq_mul]
  ring

end Color.SeparableTreeVertices
