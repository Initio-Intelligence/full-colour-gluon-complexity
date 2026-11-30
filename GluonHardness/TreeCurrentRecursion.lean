import GluonHardness.TreePartitions

/-! Multilinearity and the actual finite Berends–Giele current recursion. -/
noncomputable section
namespace Color.TreeCurrentRecursion
open FourGluonSeed TreeAmplitudeModel TreePartitions

set_option maxHeartbeats 1000000 in
theorem cubicVertex_sum_left {ι : Type*} [Fintype ι] (a b c : ColorIndex)
    (p q : R4) (B : ι → R4) (C : R4) :
    cubicVertex a b c p q (∑ i, B i) C = ∑ i, cubicVertex a b c p q (B i) C := by
  funext μ
  simp only [cubicVertex,cubicCurrent,dot,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    mul_add,mul_sub,sub_mul,Finset.mul_sum,Finset.sum_mul,
    Finset.sum_add_distrib,Finset.sum_sub_distrib]

set_option maxHeartbeats 1000000 in
theorem quarticVertex_sum_first {ι : Type*} [Fintype ι] (a b c d : ColorIndex)
    (B : ι → R4) (C D : R4) :
    quarticVertex a b c d (∑ i, B i) C D = ∑ i, quarticVertex a b c d (B i) C D := by
  funext μ
  simp only [quarticVertex,Finset.sum_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp only [dot,Finset.sum_apply,mul_sub,
    Finset.mul_sum,Finset.sum_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib]

theorem joinTwo_sum_left {ι : Type*} [Fintype ι] (p q : R4) (B : ι → Current) (C : Current) :
    joinTwo p q (∑ i, B i) C = ∑ i, joinTwo p q (B i) C := by
  funext a
  simp only [joinTwo,Finset.sum_apply]
  simp_rw [cubicVertex_sum_left]
  calc
    _ = ∑ b : ColorIndex, ∑ i : ι, ∑ c : ColorIndex,
        cubicVertex a b c p q (B i b) (C c) := by
      apply Finset.sum_congr rfl
      intro b _
      exact Finset.sum_comm
    _ = _ := Finset.sum_comm

theorem joinTwo_sum_right {ι : Type*} [Fintype ι] (p q : R4) (B : Current) (C : ι → Current) :
    joinTwo p q B (∑ i, C i) = ∑ i, joinTwo p q B (C i) := by
  rw [joinTwo_swap,joinTwo_sum_left]
  simp_rw [joinTwo_swap q p]

theorem joinThree_sum_first {ι : Type*} [Fintype ι]
    (B : ι → Current) (C D : Current) :
    joinThree (∑ i, B i) C D = ∑ i, joinThree (B i) C D := by
  funext a
  simp only [joinThree,Finset.sum_apply]
  simp_rw [quarticVertex_sum_first]
  calc
    _ = ∑ b : ColorIndex, ∑ c : ColorIndex, ∑ i : ι, ∑ d : ColorIndex,
        quarticVertex a b c d (B i b) (C c) (D d) := by
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro c _
      exact Finset.sum_comm
    _ = ∑ b : ColorIndex, ∑ i : ι, ∑ c : ColorIndex, ∑ d : ColorIndex,
        quarticVertex a b c d (B i b) (C c) (D d) := by
      apply Finset.sum_congr rfl
      intro b _
      exact Finset.sum_comm
    _ = _ := Finset.sum_comm

theorem joinThree_sum_second {ι : Type*} [Fintype ι]
    (B : Current) (C : ι → Current) (D : Current) :
    joinThree B (∑ i, C i) D = ∑ i, joinThree B (C i) D := by
  rw [← joinThree_swap_first,joinThree_sum_first]
  simp_rw [joinThree_swap_first]

theorem joinThree_sum_third {ι : Type*} [Fintype ι]
    (B C : Current) (D : ι → Current) :
    joinThree B C (∑ i, D i) = ∑ i, joinThree B C (D i) := by
  rw [← joinThree_swap_last,joinThree_sum_second]
  simp_rw [joinThree_swap_last]

theorem joinTwo_sum_sum {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p q : R4) (B : ι → Current) (C : κ → Current) :
    joinTwo p q (∑ i, B i) (∑ j, C j) = ∑ i, ∑ j, joinTwo p q (B i) (C j) := by
  rw [joinTwo_sum_left]
  simp_rw [joinTwo_sum_right]

theorem joinThree_sum_sum_sum {ι κ τ : Type*} [Fintype ι] [Fintype κ] [Fintype τ]
    (B : ι → Current) (C : κ → Current) (D : τ → Current) :
    joinThree (∑ i, B i) (∑ j, C j) (∑ k, D k) =
      ∑ i, ∑ j, ∑ k, joinThree (B i) (C j) (D k) := by
  rw [joinThree_sum_first]
  simp_rw [joinThree_sum_second]
  simp_rw [joinThree_sum_third]

/-- The sum of the actual propagated diagram currents on the specified leaf set. -/
def summedCurrent {n : ℕ} (p ε : Fin n → R4) (c : Fin n → ColorIndex)
    (S : Finset (Fin n)) : Current := ∑ t : Diagram S, t.val.current p ε c

/-- Exact canonical partition recursion. This is derived from finite tree cuts and
actual vertex multilinearity, not used as a hypothesis about the amplitude. -/
theorem current_recursion {n : ℕ} (p ε : Fin n → R4) (c : Fin n → ColorIndex)
    (S : Finset (Fin n)) :
    amputatedCurrent p ε c S =
      (∑ i : LeafCut S, (Tree.leaf i.val).amputated p ε c) +
      (∑ P : BinaryPartition S,
        joinTwo (subsetMomentum p P.val.1) (subsetMomentum p P.val.2)
          (summedCurrent p ε c P.val.1) (summedCurrent p ε c P.val.2)) +
      (∑ P : TernaryPartition S,
        joinThree (summedCurrent p ε c P.val.1.1) (summedCurrent p ε c P.val.1.2)
          (summedCurrent p ε c P.val.2)) := by
  rw [amputatedCurrent_partitions]
  simp only [summedCurrent,joinTwo_sum_sum,joinThree_sum_sum_sum]

theorem leafCut_card {n : ℕ} {S : Finset (Fin n)} (i : LeafCut S) : S.card = 1 := by
  have h := ((mem_diagrams _ _).mp i.property).2.2
  rw [← h]
  simp [Tree.leaves]

/-- At nonleaf currents, the common root propagator factors out of the actual tree sum. -/
theorem diagram_current_eq {n : ℕ} (p ε : Fin n → R4) (c : Fin n → ColorIndex)
    {S : Finset (Fin n)} (hS : 2 ≤ S.card) (t : Diagram S) :
    t.val.current p ε c =
      (dot (subsetMomentum p S) (subsetMomentum p S))⁻¹ • t.val.amputated p ε c := by
  rw [← diagram_momentum p t]
  rcases t with ⟨t,ht⟩
  cases t with
  | leaf i =>
      have hc := leafCut_card (⟨i,ht⟩ : LeafCut S)
      omega
  | cubic t u => rfl
  | quartic t u v => rfl

theorem summedCurrent_eq {n : ℕ} (p ε : Fin n → R4) (c : Fin n → ColorIndex)
    {S : Finset (Fin n)} (hS : 2 ≤ S.card) :
    summedCurrent p ε c S =
      (dot (subsetMomentum p S) (subsetMomentum p S))⁻¹ • amputatedCurrent p ε c S := by
  unfold summedCurrent
  simp_rw [diagram_current_eq p ε c hS]
  rw [← Finset.smul_sum, Finset.sum_coe_sort]
  rfl

theorem current_equation {n : ℕ} (p ε : Fin n → R4) (c : Fin n → ColorIndex)
    {S : Finset (Fin n)} (hS : 2 ≤ S.card)
    (hP : dot (subsetMomentum p S) (subsetMomentum p S) ≠ 0) :
    dot (subsetMomentum p S) (subsetMomentum p S) • summedCurrent p ε c S =
      amputatedCurrent p ε c S := by
  rw [summedCurrent_eq p ε c hS,smul_smul,mul_inv_cancel₀ hP,one_smul]

theorem current_recursion_nonleaf {n : ℕ} (p ε : Fin n → R4) (c : Fin n → ColorIndex)
    {S : Finset (Fin n)} (hS : 2 ≤ S.card) :
    amputatedCurrent p ε c S =
      (∑ P : BinaryPartition S,
        joinTwo (subsetMomentum p P.val.1) (subsetMomentum p P.val.2)
          (summedCurrent p ε c P.val.1) (summedCurrent p ε c P.val.2)) +
      (∑ P : TernaryPartition S,
        joinThree (summedCurrent p ε c P.val.1.1) (summedCurrent p ε c P.val.1.2)
          (summedCurrent p ε c P.val.2)) := by
  rw [current_recursion]
  have hz : (∑ i : LeafCut S, (Tree.leaf i.val).amputated p ε c) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have hc := leafCut_card i
    omega
  rw [hz,zero_add]

#print axioms current_equation
#print axioms current_recursion_nonleaf
#print axioms cubicVertex_sum_left
#print axioms quarticVertex_sum_first
#print axioms current_recursion
end Color.TreeCurrentRecursion
