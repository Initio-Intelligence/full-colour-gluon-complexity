import GluonHardness.ClosedColorGraph

namespace Color

theorem G_value_cases : ∀ a b c : ColorIndex,
    G a b c = (0,0) ∨ G a b c = (1,0) ∨ G a b c = (-1,0) ∨
    G a b c = (2,0) ∨ G a b c = (-2,0) ∨ G a b c = (0,1) ∨ G a b c = (0,-1) := by
  decide +kernel

theorem abs_interpret_G_le_two (a b c : ColorIndex) : |interpret (G a b c)| ≤ 2 := by
  have hs : Real.sqrt 3 ≤ 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  rcases G_value_cases a b c with h | h | h | h | h | h | h <;>
    rw [h] <;> simp [interpret, abs_of_nonneg (Real.sqrt_nonneg 3), hs]

end Color

namespace ClosedColorGraph
open Color

/-- The incidence equivalence proves the cubic handshaking identity. -/
theorem cubic_port_count {v e : ℕ} (g : CubicGraph v e) : 3*v = 2*e := by
  have h := Fintype.card_congr g.incidence
  simp only [Fintype.card_prod, Fintype.card_fin] at h
  omega

theorem assignmentWeight_bound {v e : ℕ} (g : CubicGraph v e)
    (colors : Fin e → ColorIndex) : |assignmentWeight g colors| ≤ (2 : ℝ)^v := by
  unfold assignmentWeight
  rw [Finset.abs_prod]
  calc
    _ ≤ ∏ _i : Fin v, (2 : ℝ) := Finset.prod_le_prod₀
      (fun _ _ => abs_nonneg _) (fun _ _ => abs_interpret_G_le_two _ _ _)
    _ = _ := by simp

theorem realEvaluation_bound {v e : ℕ} (g : CubicGraph v e) :
    |realEvaluation g| ≤ (8 : ℝ)^e * (2 : ℝ)^v := by
  unfold realEvaluation
  calc
    _ ≤ ∑ colors : Fin e → ColorIndex, |assignmentWeight g colors| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _colors : Fin e → ColorIndex, (2 : ℝ)^v :=
      Finset.sum_le_sum (fun colors _ => assignmentWeight_bound g colors)
    _ = _ := by simp [ColorIndex]

/-- The signed exact integer output has a linear-in-vertices binary magnitude bound. -/
theorem integerEvaluation_binary_bound {v e : ℕ} (g : CubicGraph v e) :
    |integerEvaluation g| ≤ (2 : ℤ)^(6*v) := by
  have h : |(integerEvaluation g : ℝ)| ≤ (2 : ℝ)^(6*v) := by
    rw [← realEvaluation_eq_integer]
    calc
      _ ≤ (8 : ℝ)^e * (2 : ℝ)^v := realEvaluation_bound g
      _ = (2 : ℝ)^(3*e+v) := by rw [pow_add, pow_mul]; norm_num
      _ ≤ _ := by
        apply pow_le_pow_right₀ (by norm_num)
        have hc := cubic_port_count g
        omega
  exact_mod_cast h

#print axioms cubic_port_count
#print axioms realEvaluation_bound
#print axioms integerEvaluation_binary_bound
end ClosedColorGraph
