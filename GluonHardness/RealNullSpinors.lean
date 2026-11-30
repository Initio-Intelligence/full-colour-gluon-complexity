import GluonHardness.SpinorEikonal
import GluonHardness.FourGluonSeed

/-! Real null momenta of either energy sign and their spinor brackets in the
(+---) convention. The construction includes both spinor-coordinate charts. -/
noncomputable section
namespace Color.RealNullSpinors
open FourGluonSeed SpinorEikonal
abbrev Spinor := Fin 2 → ℂ

def momentumOf (u : Spinor) : R4 :=
  ![(Complex.normSq (u 0) + Complex.normSq (u 1))/2,
    (u 0).re * (u 1).re + (u 0).im * (u 1).im,
    (u 0).re * (u 1).im - (u 0).im * (u 1).re,
    (Complex.normSq (u 0) - Complex.normSq (u 1))/2]

theorem bracket_normSq (u v : Spinor) :
    Complex.normSq (bracket u v) = 2 * dot (momentumOf u) (momentumOf v) := by
  simp [bracket, momentumOf, dot, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
    Matrix.cons_val_two, Matrix.cons_val_three]
  ring

private theorem future_chart (p : R4) (ht : 0 ≤ p 0) (hn : dot p p = 0) :
    ∃ u : Spinor, momentumOf u = p := by
  unfold dot at hn
  have hz : 0 ≤ p 0 + p 3 := by nlinarith [sq_nonneg (p 1), sq_nonneg (p 2)]
  by_cases h : p 0 + p 3 = 0
  · have hx : p 1 = 0 := by nlinarith [sq_nonneg (p 2)]
    have hy : p 2 = 0 := by nlinarith [sq_nonneg (p 1)]
    let q := Real.sqrt (2 * p 0)
    refine ⟨![0, (q : ℂ)], ?_⟩
    have hq : q*q = 2*p 0 := Real.mul_self_sqrt (by positivity)
    funext i
    fin_cases i <;> simp [momentumOf, Complex.normSq_apply, Matrix.cons_val_two,
      Matrix.cons_val_three, hq, hx, hy] <;> linarith
  · let q := Real.sqrt (p 0 + p 3)
    have hq : q*q = p 0 + p 3 := Real.mul_self_sqrt hz
    have hpos : 0 < q := Real.sqrt_pos.mpr (lt_of_le_of_ne hz (Ne.symm h))
    refine ⟨![(q : ℂ), (⟨p 1/q,p 2/q⟩ : ℂ)], ?_⟩
    have hd : p 1/q * (p 1/q) + p 2/q * (p 2/q) = p 0 - p 3 := by
      field_simp
      nlinarith [show q^2 = p 0+p 3 by nlinarith]
    funext i
    fin_cases i <;> simp [momentumOf, Complex.normSq_apply, Matrix.cons_val_two,
      Matrix.cons_val_three, hd, hq] <;> field_simp

/-- The sign accounts for incoming negative-energy legs in all-outgoing kinematics. -/
theorem exists_signed (p : R4) (hn : dot p p = 0) :
    ∃ (e : ℝ) (u : Spinor), (e=1 ∨ e= -1) ∧ p = e • momentumOf u := by
  by_cases ht : 0 ≤ p 0
  · obtain ⟨u,hu⟩ := future_chart p ht hn
    exact ⟨1,u,Or.inl rfl,by simp [hu]⟩
  · have hneg : dot (-p) (-p) = 0 := by simpa [dot] using hn
    obtain ⟨u,hu⟩ := future_chart (-p) (by change 0 ≤ -p 0; linarith) hneg
    exact ⟨-1,u,Or.inr rfl,by simp [hu]⟩

theorem signed_bracket_normSq {p q : R4} {a b : ℝ} {u v : Spinor}
    (ha : a=1 ∨ a= -1) (hb : b=1 ∨ b= -1)
    (hp : p=a • momentumOf u) (hq : q=b • momentumOf v) :
    Complex.normSq (bracket u v) = |2*dot p q| := by
  subst p; subst q
  have pos := Complex.normSq_nonneg (bracket u v)
  rw [bracket_normSq] at pos ⊢
  have factor : 2*dot (a • momentumOf u) (b • momentumOf v) =
      (a*b)*(2*dot (momentumOf u) (momentumOf v)) := by simp [dot]; ring
  rw [factor, abs_mul, abs_of_nonneg pos]
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num

#print axioms bracket_normSq
#print axioms exists_signed
#print axioms signed_bracket_normSq
end Color.RealNullSpinors
