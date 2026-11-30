import GluonHardness.TreeWard
import GluonHardness.TreeCurrentRecursion

/-! Exact induction equations for the actual summed tree currents. The global
partition-refinement cancellation is not assumed as a Ward theorem. -/
noncomputable section
namespace Color.TreeWardInduction
open FourGluonSeed TreeAmplitudeModel TreePartitions TreeCurrentRecursion TreeWard

def Transverse (P : R4) (J : Current) : Prop := ∀ a, dot P (J a) = 0

/-- Lie-color contraction with the symmetric Lorentz pairing. -/
def bracket (a : ColorIndex) (B C : Current) : ℝ :=
  ∑ b : ColorIndex, ∑ c : ColorIndex, structureConstant b c a * dot (B b) (C c)

theorem dot_smul_left (P Q : R4) (r : ℝ) : dot (r • P) Q = r*dot P Q := by
  rw [dot_comm, dot_smul_right, dot_comm Q P]

theorem bracket_smul_left (a : ColorIndex) (B C : Current) (r : ℝ) :
    bracket a (r • B) C = r * bracket a B C := by
  simp only [bracket,Pi.smul_apply,dot_smul_left,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  ring

theorem bracket_smul_right (a : ColorIndex) (B C : Current) (r : ℝ) :
    bracket a B (r • C) = r * bracket a B C := by
  simp only [bracket,Pi.smul_apply,dot_smul_right,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  ring

theorem bracket_skew (a : ColorIndex) (B C : Current) : bracket a C B = -bracket a B C := by
  unfold bracket
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro b _
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro c _
  rw [f_swap c b a,dot_comm]
  ring

theorem joinTwo_divergence (P Q : R4) (B C : Current)
    (hB : Transverse P B) (hC : Transverse Q C) (a : ColorIndex) :
    dot (P+Q) (joinTwo P Q B C a) =
      bracket a (dot P P • B) C - bracket a B (dot Q Q • C) := by
  unfold joinTwo
  rw [dot_sum_right]
  simp_rw [dot_sum_right,cubicVertex,dot_smul_right]
  simp_rw [cubic_divergence_transverse P Q _ _ (hB _) (hC _)]
  rw [bracket_smul_left,bracket_smul_right]
  simp only [bracket,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  ring

theorem diagrams_singleton {n : ℕ} (i : Fin n) : diagrams {i} = {Tree.leaf i} := by
  ext t
  rw [mem_diagrams]
  constructor
  · intro h
    have hc : t.leaves.length = 1 := by
      rw [← List.toFinset_card_of_nodup h.2.1,h.2.2]
      simp
    obtain ⟨j,rfl⟩ := t.leaves_length_one hc
    have hj : j = i := by simpa [Tree.leaves] using h.2.2
    subst j
    simp
  · intro h
    simp only [Finset.mem_singleton] at h
    subst t
    simp [Tree.Canonical,Tree.leaves]

theorem summedCurrent_singleton {n : ℕ} (p ε : Fin n → R4) (c : Fin n → ColorIndex)
    (i : Fin n) : summedCurrent p ε c {i} = fun a => if a = c i then ε i else 0 := by
  unfold summedCurrent
  rw [Finset.sum_coe_sort,diagrams_singleton,Finset.sum_singleton]
  rfl

/-- The interaction source omits the freely propagated one-leaf external state. -/
def nonlinearSource {n : ℕ} (p ε : Fin n → R4) (c : Fin n → ColorIndex)
    (S : Finset (Fin n)) : Current := if 2 ≤ S.card then amputatedCurrent p ε c S else 0

theorem current_equation_nonempty {n : ℕ} (p ε : Fin n → R4) (c : Fin n → ColorIndex)
    {S : Finset (Fin n)} (hS : S.Nonempty) (hp : ∀ i ∈ S, dot (p i) (p i) = 0)
    (hP : 2 ≤ S.card → dot (subsetMomentum p S) (subsetMomentum p S) ≠ 0) :
    dot (subsetMomentum p S) (subsetMomentum p S) • summedCurrent p ε c S =
      nonlinearSource p ε c S := by
  by_cases hcard : 2 ≤ S.card
  · rw [nonlinearSource,if_pos hcard]
    exact current_equation p ε c hcard (hP hcard)
  · have hc := Finset.card_pos.mpr hS
    have he : S.card = 1 := by omega
    obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp he
    have hi := hp i (by simp)
    simp only [subsetMomentum,Finset.sum_singleton,hi,zero_smul,
      nonlinearSource,Finset.card_singleton,show ¬ 2 ≤ 1 by omega,if_false]

theorem subsetMomentum_union {n : ℕ} (p : Fin n → R4) {A B : Finset (Fin n)}
    (hd : Disjoint A B) : subsetMomentum p (A ∪ B) = subsetMomentum p A + subsetMomentum p B := by
  exact Finset.sum_union hd

theorem binary_subsets {n : ℕ} {S : Finset (Fin n)} (P : BinaryPartition S) :
    P.val.1 ⊆ S ∧ P.val.2 ⊆ S := by
  constructor
  · intro i hi
    rw [← P.property.2.2.2.1]
    exact Finset.mem_union_left _ hi
  · intro i hi
    rw [← P.property.2.2.2.1]
    exact Finset.mem_union_right _ hi

/-- The exact all-multiplicity induction equation. Its transversality hypotheses
are only on strictly smaller child sets; the conclusion is an explicit source
sum, not the unproved claim that this sum vanishes. -/
theorem divergence_induction_equation {n : ℕ} (p ε : Fin n → R4) (c : Fin n → ColorIndex)
    {S : Finset (Fin n)} (hS : 2 ≤ S.card)
    (hp : ∀ i ∈ S, dot (p i) (p i) = 0)
    (hP : ∀ A ⊆ S, 2 ≤ A.card → A.card < S.card →
      dot (subsetMomentum p A) (subsetMomentum p A) ≠ 0)
    (hT : ∀ A ⊆ S, A.card < S.card → Transverse (subsetMomentum p A) (summedCurrent p ε c A))
    (a : ColorIndex) :
    dot (subsetMomentum p S) (amputatedCurrent p ε c S a) =
      (∑ P : BinaryPartition S,
        (bracket a (nonlinearSource p ε c P.val.1) (summedCurrent p ε c P.val.2) -
         bracket a (summedCurrent p ε c P.val.1) (nonlinearSource p ε c P.val.2))) +
      (∑ P : TernaryPartition S,
        dot (subsetMomentum p S)
          (joinThree (summedCurrent p ε c P.val.1.1) (summedCurrent p ε c P.val.1.2)
            (summedCurrent p ε c P.val.2) a)) := by
  rw [current_recursion_nonleaf p ε c hS]
  simp only [Pi.add_apply,Finset.sum_apply,dot_add_right,dot_sum_right]
  congr 1
  apply Finset.sum_congr rfl
  intro P _
  have hsub := binary_subsets P
  have hc := binary_card_lt P
  have hm : subsetMomentum p S = subsetMomentum p P.val.1 + subsetMomentum p P.val.2 := by
    exact (congrArg (subsetMomentum p) P.property.2.2.2.1).symm.trans
      (subsetMomentum_union p P.property.2.2.1)
  rw [hm,joinTwo_divergence _ _ _ _ (hT _ hsub.1 hc.1) (hT _ hsub.2 hc.2)]
  rw [current_equation_nonempty p ε c P.property.1
      (fun i hi => hp i (hsub.1 hi)) (fun h => hP _ hsub.1 h hc.1),
    current_equation_nonempty p ε c P.property.2.1
      (fun i hi => hp i (hsub.2 hi)) (fun h => hP _ hsub.2 h hc.2)]

theorem dot_sum_left {ι : Type*} [Fintype ι] (B : ι → R4) (C : R4) :
    dot (∑ i, B i) C = ∑ i, dot (B i) C := by
  rw [dot_comm,dot_sum_right]
  simp_rw [dot_comm C]

theorem bracket_sum_left {ι : Type*} [Fintype ι] (a : ColorIndex)
    (B : ι → Current) (C : Current) :
    bracket a (∑ i, B i) C = ∑ i, bracket a (B i) C := by
  simp only [bracket,Finset.sum_apply,dot_sum_left,Finset.mul_sum]
  calc
    _ = ∑ b : ColorIndex, ∑ i : ι, ∑ c : ColorIndex,
        structureConstant b c a * dot (B i b) (C c) := by
      apply Finset.sum_congr rfl
      intro b _
      exact Finset.sum_comm
    _ = _ := Finset.sum_comm

theorem bracket_sum_right {ι : Type*} [Fintype ι] (a : ColorIndex)
    (B : Current) (C : ι → Current) :
    bracket a B (∑ i, C i) = ∑ i, bracket a B (C i) := by
  rw [bracket_skew,bracket_sum_left]
  simp_rw [bracket_skew a B,Finset.sum_neg_distrib,neg_neg]

theorem bracket_joinTwo (a : ColorIndex) (P Q : R4) (B C D : Current) :
    bracket a (joinTwo P Q B C) D =
      -(∑ b : ColorIndex, ∑ c : ColorIndex, ∑ d : ColorIndex, ∑ e : ColorIndex,
        structureConstant a d e * structureConstant b c e *
          dot (cubicCurrent P Q (-(P+Q)) (B b) (C c)) (D d)) := by
  have hj : joinTwo P Q B C = ∑ b : ColorIndex, ∑ c : ColorIndex,
      (fun e => cubicVertex e b c P Q (B b) (C c)) := by
    funext e
    simp only [joinTwo,Finset.sum_apply]
  rw [hj]
  simp_rw [bracket_sum_left]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro b _
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro c _
  unfold bracket
  rw [Finset.sum_comm,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro d _
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro e _
  dsimp only
  rw [cubicVertex,dot_smul_left,f_swap d e a,f_cyclic d e a]
  ring

theorem joinThree_divergence (a : ColorIndex) (P Q R : R4) (B C D : Current) :
    dot (P+Q+R) (joinThree B C D a) =
      -(bracket a (joinTwo P Q B C) D + bracket a (joinTwo P R B D) C +
        bracket a (joinTwo Q R C D) B) := by
  unfold joinThree
  simp_rw [dot_sum_right,quartic_divergence]
  rw [bracket_joinTwo,bracket_joinTwo,bracket_joinTwo]
  have hT : (∑ b : ColorIndex, ∑ d : ColorIndex, ∑ c : ColorIndex, ∑ e : ColorIndex,
      structureConstant a c e * structureConstant b d e *
        dot (cubicCurrent P R (-(P+R)) (B b) (D d)) (C c)) =
      ∑ b : ColorIndex, ∑ c : ColorIndex, ∑ d : ColorIndex, ∑ e : ColorIndex,
      structureConstant a c e * structureConstant b d e *
        dot (cubicCurrent P R (-(P+R)) (B b) (D d)) (C c) := by
    apply Finset.sum_congr rfl
    intro b _
    exact Finset.sum_comm
  have hS : (∑ c : ColorIndex, ∑ d : ColorIndex, ∑ b : ColorIndex, ∑ e : ColorIndex,
      structureConstant a b e * structureConstant c d e *
        dot (cubicCurrent Q R (-(Q+R)) (C c) (D d)) (B b)) =
      ∑ b : ColorIndex, ∑ c : ColorIndex, ∑ d : ColorIndex, ∑ e : ColorIndex,
      structureConstant a b e * structureConstant c d e *
        dot (cubicCurrent Q R (-(Q+R)) (C c) (D d)) (B b) := by
    calc
      _ = ∑ c : ColorIndex, ∑ b : ColorIndex, ∑ d : ColorIndex, ∑ e : ColorIndex,
          structureConstant a b e * structureConstant c d e *
            dot (cubicCurrent Q R (-(Q+R)) (C c) (D d)) (B b) := by
        apply Finset.sum_congr rfl
        intro c _
        exact Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [hT,hS]
  simp only [Finset.sum_add_distrib]
  ring

def quarticWard (a : ColorIndex) (B C D E : Current) : ℝ :=
  bracket a B (joinThree C D E) + bracket a C (joinThree B D E) +
  bracket a D (joinThree B C E) + bracket a E (joinThree B C D)

theorem quarticWard_sum_first {ι : Type*} [Fintype ι] (a : ColorIndex)
    (B : ι → Current) (C D E : Current) :
    quarticWard a (∑ i, B i) C D E = ∑ i, quarticWard a (B i) C D E := by
  simp only [quarticWard,joinThree_sum_first,bracket_sum_left,bracket_sum_right,
    Finset.sum_add_distrib]

theorem quarticWard_sum_second {ι : Type*} [Fintype ι] (a : ColorIndex)
    (B : Current) (C : ι → Current) (D E : Current) :
    quarticWard a B (∑ i, C i) D E = ∑ i, quarticWard a B (C i) D E := by
  simp only [quarticWard,joinThree_sum_first,joinThree_sum_second,
    bracket_sum_left,bracket_sum_right,Finset.sum_add_distrib]

theorem quarticWard_sum_third {ι : Type*} [Fintype ι] (a : ColorIndex)
    (B C : Current) (D : ι → Current) (E : Current) :
    quarticWard a B C (∑ i, D i) E = ∑ i, quarticWard a B C (D i) E := by
  simp only [quarticWard,joinThree_sum_second,joinThree_sum_third,
    bracket_sum_left,bracket_sum_right,Finset.sum_add_distrib]

theorem quarticWard_sum_fourth {ι : Type*} [Fintype ι] (a : ColorIndex)
    (B C D : Current) (E : ι → Current) :
    quarticWard a B C D (∑ i, E i) = ∑ i, quarticWard a B C D (E i) := by
  simp only [quarticWard,joinThree_sum_third,bracket_sum_left,bracket_sum_right,
    Finset.sum_add_distrib]

def basisCurrent (b : ColorIndex) (B : R4) : Current := fun x => if x = b then B else 0

theorem current_basis_sum (B : Current) : B = ∑ b : ColorIndex, basisCurrent b (B b) := by
  funext a
  simp [basisCurrent,Finset.sum_apply]

theorem bracket_basis_left (a b : ColorIndex) (B : R4) (C : Current) :
    bracket a (basisCurrent b B) C = ∑ e : ColorIndex, structureConstant a b e * dot B (C e) := by
  unfold bracket basisCurrent
  rw [Finset.sum_eq_single b]
  · simp only [ite_true]
    apply Finset.sum_congr rfl
    intro e _
    rw [f_cyclic b e a]
  · intro x _ hx
    simp [hx,dot]
  · simp

theorem quarticWard_basis (a b c d e : ColorIndex) (B C D E : R4) :
    quarticWard a (basisCurrent b B) (basisCurrent c C) (basisCurrent d D) (basisCurrent e E) = 0 := by
  unfold quarticWard
  rw [bracket_basis_left,bracket_basis_left,bracket_basis_left,bracket_basis_left]
  have hj (x y z w : ColorIndex) (X Y Z : R4) :
      joinThree (basisCurrent x X) (basisCurrent y Y) (basisCurrent z Z) w =
        quarticVertex w x y z X Y Z := joinThree_leaves X Y Z x y z w
  simp_rw [hj]
  simpa only [Finset.sum_add_distrib] using quartic_source_cancellation a b c d e B C D E

theorem quarticWard_zero (a : ColorIndex) (B C D E : Current) : quarticWard a B C D E = 0 := by
  rw [current_basis_sum B,current_basis_sum C,current_basis_sum D,current_basis_sum E]
  rw [quarticWard_sum_first]
  simp_rw [quarticWard_sum_second,quarticWard_sum_third,quarticWard_sum_fourth,quarticWard_basis]
  simp

/-- The four-child cancellation lifted to arbitrary correlated color currents. -/
theorem joinThree_source_cancellation (a : ColorIndex) (B C D E : Current) :
    bracket a (joinThree B C D) E + bracket a (joinThree B C E) D +
    bracket a (joinThree B D E) C + bracket a (joinThree C D E) B = 0 := by
  have h := quarticWard_zero a B C D E
  unfold quarticWard at h
  rw [bracket_skew a E,bracket_skew a D,bracket_skew a C,bracket_skew a B]
  linear_combination -h

#print axioms joinThree_divergence
#print axioms joinThree_source_cancellation
#print axioms joinTwo_divergence
#print axioms current_equation_nonempty
#print axioms divergence_induction_equation
end Color.TreeWardInduction
