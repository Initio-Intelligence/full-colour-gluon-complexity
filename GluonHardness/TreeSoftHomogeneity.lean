import GluonHardness.TreeSoftRecoil
import GluonHardness.TreeCurrentRecursion

/-! Exact simultaneous momentum homogeneity of pure-soft tree currents. -/
noncomputable section
namespace Color.TreeSoftHomogeneity
open FourGluonSeed TreeAmplitudeModel TreePartitions TreeCurrentRecursion

theorem tree_momentum_scale {n : ℕ} (p : Fin n → R4) (T : Tree n) (t : ℝ) :
    T.momentum (t • p) = t • T.momentum p := by
  induction T with
  | leaf i => rfl
  | cubic T U hT hU => simp only [Tree.momentum,hT,hU,smul_add]
  | quartic T U V hT hU hV => simp only [Tree.momentum,hT,hU,hV,smul_add]

theorem cubicVertex_scale (a b c : ColorIndex) (p q B C : R4) (t x y : ℝ) :
    cubicVertex a b c (t • p) (t • q) (x • B) (y • C) =
      (t*x*y) • cubicVertex a b c p q B C := by
  funext μ
  simp only [cubicVertex,cubicCurrent,dot,Pi.smul_apply,Pi.add_apply,Pi.sub_apply,Pi.neg_apply,smul_eq_mul]
  ring

theorem quarticVertex_scale (a b c d : ColorIndex) (B C D : R4) (x y z : ℝ) :
    quarticVertex a b c d (x • B) (y • C) (z • D) =
      (x*y*z) • quarticVertex a b c d B C D := by
  funext μ
  simp only [quarticVertex,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  simp only [dot,Pi.smul_apply,smul_eq_mul]
  ring

theorem joinTwo_scale (p q : R4) (B C : Current) (t x y : ℝ) :
    joinTwo (t • p) (t • q) (x • B) (y • C) = (t*x*y) • joinTwo p q B C := by
  funext a
  simp only [joinTwo,Pi.smul_apply,cubicVertex_scale,Finset.smul_sum]

theorem joinThree_scale (B C D : Current) (x y z : ℝ) :
    joinThree (x • B) (y • C) (z • D) = (x*y*z) • joinThree B C D := by
  funext a
  simp only [joinThree,Pi.smul_apply,quarticVertex_scale,Finset.smul_sum]

theorem inverse_square_scale (P : R4) (t : ℝ) :
    (dot (t • P) (t • P))⁻¹ = t ^ (-2 : ℤ) * (dot P P)⁻¹ := by
  simp only [TreeSoftRecoil.dot_smul_left,dot_smul_right,mul_inv_rev,zpow_neg,zpow_ofNat]
  simp only [pow_two,mul_inv_rev]
  ring

theorem cubic_power (t : ℝ) (ht : t ≠ 0) (a b : ℤ) :
    t*t^a*t^b = t^(1+a+b) := by
  rw [zpow_add₀ ht,zpow_add₀ ht,zpow_one]

theorem quartic_power (t : ℝ) (ht : t ≠ 0) (a b c : ℤ) :
    t^a*t^b*t^c = t^(a+b+c) := by
  rw [zpow_add₀ ht,zpow_add₀ ht]

/-- Exact degree 1-L, with integer powers retaining negative exponents. -/
theorem tree_current_scale {n : ℕ} (p ε : Fin n → R4) (c : Fin n → ColorIndex)
    (T : Tree n) (t : ℝ) (ht : t ≠ 0) :
    T.current (t • p) ε c = t ^ (1-(T.leaves.length : ℤ)) • T.current p ε c := by
  induction T with
  | leaf i => simp [Tree.current,Tree.leaves]
  | cubic T U hT hU =>
    simp only [Tree.current,tree_momentum_scale,hT,hU,← smul_add,joinTwo_scale,
      inverse_square_scale,cubic_power t ht,smul_smul,Tree.leaves,List.length_append,Nat.cast_add]
    congr 1
    rw [mul_assoc, mul_comm ((dot (T.momentum p + U.momentum p) (T.momentum p + U.momentum p))⁻¹)]
    rw [← mul_assoc,← zpow_add₀ ht]
    congr 2
    omega
  | quartic T U V hT hU hV =>
    simp only [Tree.current,tree_momentum_scale,hT,hU,hV,← smul_add,joinThree_scale,
      inverse_square_scale,quartic_power t ht,smul_smul,Tree.leaves,List.length_append,Nat.cast_add]
    congr 1
    rw [mul_assoc, mul_comm ((dot (T.momentum p + U.momentum p + V.momentum p)
      (T.momentum p + U.momentum p + V.momentum p))⁻¹)]
    rw [← mul_assoc,← zpow_add₀ ht]
    congr 2
    omega

/-- Removing a nonleaf root propagator raises the degree by two. -/
theorem tree_amputated_scale {n : ℕ} (p ε : Fin n → R4) (c : Fin n → ColorIndex)
    (T : Tree n) (hT : 2 ≤ T.leaves.length) (t : ℝ) (ht : t ≠ 0) :
    T.amputated (t • p) ε c = t ^ (3-(T.leaves.length : ℤ)) • T.amputated p ε c := by
  cases T with
  | leaf i => simp [Tree.leaves] at hT
  | cubic T U =>
    simp only [Tree.amputated,tree_momentum_scale,tree_current_scale p ε c _ t ht,
      joinTwo_scale,cubic_power t ht,Tree.leaves,List.length_append,Nat.cast_add]
    congr 2
    ring
  | quartic T U V =>
    simp only [Tree.amputated,tree_current_scale p ε c _ t ht,
      joinThree_scale,quartic_power t ht,Tree.leaves,List.length_append,Nat.cast_add]
    congr 2
    ring

theorem diagram_leaf_count {n : ℕ} {S : Finset (Fin n)} (T : Diagram S) :
    T.val.leaves.length = S.card := by
  have h := (mem_diagrams S T.val).mp T.property
  calc T.val.leaves.length = T.val.leaves.toFinset.card :=
         (List.toFinset_card_of_nodup h.2.1).symm
       _ = S.card := congrArg Finset.card h.2.2

/-- Every term in the actual finite diagram sum has the same fixed-support degree. -/
theorem summedCurrent_scale {n : ℕ} (p ε : Fin n → R4) (c : Fin n → ColorIndex)
    (S : Finset (Fin n)) (t : ℝ) (ht : t ≠ 0) :
    summedCurrent (t • p) ε c S = t ^ (1-(S.card : ℤ)) • summedCurrent p ε c S := by
  unfold summedCurrent
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro T _
  rw [tree_current_scale p ε c T.val t ht,diagram_leaf_count T]

theorem amputatedCurrent_scale {n : ℕ} (p ε : Fin n → R4) (c : Fin n → ColorIndex)
    (S : Finset (Fin n)) (hS : 2 ≤ S.card) (t : ℝ) (ht : t ≠ 0) :
    amputatedCurrent (t • p) ε c S = t ^ (3-(S.card : ℤ)) • amputatedCurrent p ε c S := by
  unfold amputatedCurrent
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro T hT
  have hl := diagram_leaf_count (⟨T,hT⟩ : Diagram S)
  change T.leaves.length = S.card at hl
  rw [tree_amputated_scale p ε c T (by omega) t ht,hl]

#print axioms tree_current_scale
#print axioms tree_amputated_scale
#print axioms summedCurrent_scale
#print axioms amputatedCurrent_scale
end Color.TreeSoftHomogeneity
