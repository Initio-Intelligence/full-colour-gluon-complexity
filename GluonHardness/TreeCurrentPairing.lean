import GluonHardness.TreeWardInduction

/-! Scalar contraction of actual color currents and local root independence.
No on-shell, transversality, or nonzero-propagator premise is needed here. -/
noncomputable section
namespace Color.TreeCurrentPairing
open FourGluonSeed TreeAmplitudeModel TreeWardInduction TreeWard

def pairCurrent (A B : Current) : ℝ := ∑ a : ColorIndex, dot (A a) (B a)

theorem pairCurrent_comm (A B : Current) : pairCurrent A B = pairCurrent B A := by
  unfold pairCurrent
  simp_rw [dot_comm]

theorem pairCurrent_smul_left (r : ℝ) (A B : Current) :
    pairCurrent (r • A) B = r * pairCurrent A B := by
  simp only [pairCurrent, Pi.smul_apply, dot_smul_left, Finset.mul_sum]

theorem pairCurrent_smul_right (r : ℝ) (A B : Current) :
    pairCurrent A (r • B) = r * pairCurrent A B := by
  simp only [pairCurrent, Pi.smul_apply, dot_smul_right, Finset.mul_sum]

theorem pairCurrent_sum_left {ι : Type*} [Fintype ι] (A : ι → Current) (B : Current) :
    pairCurrent (∑ i, A i) B = ∑ i, pairCurrent (A i) B := by
  simp only [pairCurrent, Finset.sum_apply, dot_sum_left]
  exact Finset.sum_comm

theorem pairCurrent_sum_right {ι : Type*} [Fintype ι] (A : Current) (B : ι → Current) :
    pairCurrent A (∑ i, B i) = ∑ i, pairCurrent A (B i) := by
  simp only [pairCurrent, Finset.sum_apply, dot_sum_right]
  exact Finset.sum_comm

theorem pairCurrent_basis_left (a : ColorIndex) (A : R4) (B : Current) :
    pairCurrent (basisCurrent a A) B = dot A (B a) := by
  unfold pairCurrent basisCurrent
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    simp [hb, dot]
  · simp

theorem cubicVertex_root_cyclic (a b c : ColorIndex) (p q : R4) (A B C : R4) :
    dot A (cubicVertex a b c q (-(p+q)) B C) =
      dot C (cubicVertex c a b p q A B) := by
  have hp : -(q + -(p+q)) = p := by abel
  simp only [cubicVertex, dot_smul_right, hp]
  rw [f_cyclic b c a, cubicCurrent_cyclic, dot_comm (cubicCurrent p q (-(p+q)) A B) C]

theorem pair_joinTwo_cyclic (p q : R4) (A B C : Current) :
    pairCurrent A (joinTwo q (-(p+q)) B C) =
      pairCurrent C (joinTwo p q A B) := by
  simp only [pairCurrent, joinTwo, dot_sum_right]
  simp_rw [cubicVertex_root_cyclic]
  calc
    _ = ∑ a : ColorIndex, ∑ c : ColorIndex, ∑ b : ColorIndex,
        dot (C c) (cubicVertex c a b p q (A a) (B b)) := by
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- Cyclic root change with all three incoming momenta explicitly supplied. -/
theorem pair_joinTwo_cyclic_of_conservation (p q r : R4) (A B C : Current)
    (h : p + q + r = 0) :
    pairCurrent A (joinTwo q r B C) = pairCurrent C (joinTwo p q A B) := by
  have hr : r = -(p+q) := eq_neg_of_add_eq_zero_right h
  subst r
  exact pair_joinTwo_cyclic p q A B C

/-- Exchange the output leg with the first input leg of a cubic vertex. -/
theorem pair_joinTwo_root_swap (p q : R4) (A B C : Current) :
    pairCurrent A (joinTwo p q B C) =
      pairCurrent B (joinTwo (-(p+q)) q A C) := by
  have h := pair_joinTwo_cyclic_of_conservation p q (-(p+q)) B C A (by abel)
  rw [← joinTwo_swap q (-(p+q)) C A] at h
  exact h.symm

theorem pair_joinThree_root_swap (A B C D : Current) :
    pairCurrent A (joinThree B C D) = pairCurrent B (joinThree A C D) := by
  simp only [pairCurrent, joinThree, dot_sum_right]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro d _
  exact (quartic_root_swap a b c d (A a) (B b) (C c) (D d)).symm

theorem pair_joinThree_root_third (A B C D : Current) :
    pairCurrent A (joinThree B C D) = pairCurrent C (joinThree A B D) := by
  rw [← joinThree_swap_first B C D, pair_joinThree_root_swap]

theorem pair_joinThree_root_fourth (A B C D : Current) :
    pairCurrent A (joinThree B C D) = pairCurrent D (joinThree A B C) := by
  rw [← joinThree_swap_last B C D, pair_joinThree_root_third]

#print axioms pair_joinTwo_cyclic_of_conservation
#print axioms pair_joinTwo_root_swap
#print axioms pair_joinThree_root_swap
#print axioms pair_joinThree_root_third
#print axioms pair_joinThree_root_fourth
end Color.TreeCurrentPairing
