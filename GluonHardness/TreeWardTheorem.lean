import GluonHardness.TreeWardInduction
import GluonHardness.TreePartitionRefinement

/-! Assembly of the arbitrary-multiplicity Ward induction for the actual finite
color-dressed tree currents. -/
noncomputable section
namespace Color.TreeWardTheorem
open FourGluonSeed TreeAmplitudeModel TreePartitions TreeCurrentRecursion
open TreeWard TreeWardInduction TreePartitionRefinement

theorem dot_add_left (A B C : R4) : dot (A+B) C = dot A C + dot B C := by
  rw [dot_comm,dot_add_right,dot_comm C A,dot_comm C B]

theorem bracket_add_left (a : ColorIndex) (A B C : Current) :
    bracket a (A+B) C = bracket a A C + bracket a B C := by
  simp only [bracket,Pi.add_apply,dot_add_left,mul_add,Finset.sum_add_distrib]

theorem nonlinearSource_recursion {n : ℕ} (p ε : Fin n → R4)
    (c : Fin n → ColorIndex) (S : Finset (Fin n)) :
    nonlinearSource p ε c S =
      (∑ P : BinaryPartition S,
        joinTwo (subsetMomentum p P.val.1) (subsetMomentum p P.val.2)
          (summedCurrent p ε c P.val.1) (summedCurrent p ε c P.val.2)) +
      (∑ P : TernaryPartition S,
        joinThree (summedCurrent p ε c P.val.1.1) (summedCurrent p ε c P.val.1.2)
          (summedCurrent p ε c P.val.2)) := by
  by_cases hS : 2 ≤ S.card
  · rw [nonlinearSource,if_pos hS]
    exact current_recursion_nonleaf p ε c hS
  · rw [nonlinearSource,if_neg hS]
    have hB (P : BinaryPartition S) : False := by
      have h := binary_card_lt P
      have h' := Finset.card_pos.mpr P.property.1
      omega
    have hT (P : TernaryPartition S) : False := by
      have h := ternary_card_lt P
      have h' := Finset.card_pos.mpr P.property.1
      omega
    rw [Finset.sum_eq_zero (fun P _ => (hB P).elim),
      Finset.sum_eq_zero (fun P _ => (hT P).elim),zero_add]

theorem bracket_source_expansion {n : ℕ} (p ε : Fin n → R4)
    (c : Fin n → ColorIndex) (S : Finset (Fin n)) (a : ColorIndex) (B : Current) :
    bracket a (nonlinearSource p ε c S) B =
      (∑ P : BinaryPartition S,
        bracket a (joinTwo (subsetMomentum p P.val.1) (subsetMomentum p P.val.2)
          (summedCurrent p ε c P.val.1) (summedCurrent p ε c P.val.2)) B) +
      (∑ P : TernaryPartition S,
        bracket a (joinThree (summedCurrent p ε c P.val.1.1) (summedCurrent p ε c P.val.1.2)
          (summedCurrent p ε c P.val.2)) B) := by
  rw [nonlinearSource_recursion,bracket_add_left,bracket_sum_left,bracket_sum_left]

theorem ternary_momentum {n : ℕ} (p : Fin n → R4) {S : Finset (Fin n)}
    (P : TernaryPartition S) :
    subsetMomentum p S =
      subsetMomentum p P.val.1.1 + subsetMomentum p P.val.1.2 + subsetMomentum p P.val.2 := by
  have h := (congrArg (subsetMomentum p) P.property.2.2.2.2.2.1).symm
  rw [subsetMomentum_union p P.property.2.2.2.2.1,
    subsetMomentum_union p P.property.2.2.2.1] at h
  exact h

/-- The ordered cubic-source refinements cancel the full quartic divergence. -/
theorem cubic_refinement_cancellation {n : ℕ} (p ε : Fin n → R4)
    (c : Fin n → ColorIndex) (S : Finset (Fin n)) (a : ColorIndex) :
    (∑ P : OrderedBinaryPartition S, ∑ Q : BinaryPartition P.val.1,
      bracket a (joinTwo (subsetMomentum p Q.val.1) (subsetMomentum p Q.val.2)
        (summedCurrent p ε c Q.val.1) (summedCurrent p ε c Q.val.2))
        (summedCurrent p ε c P.val.2)) =
      -(∑ P : TernaryPartition S, dot (subsetMomentum p S)
        (joinThree (summedCurrent p ε c P.val.1.1) (summedCurrent p ε c P.val.1.2)
          (summedCurrent p ε c P.val.2) a)) := by
  rw [sum_cubicRefinement S (fun A B C =>
    bracket a (joinTwo (subsetMomentum p A) (subsetMomentum p B)
      (summedCurrent p ε c A) (summedCurrent p ε c B)) (summedCurrent p ε c C))]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro P _
  rw [ternary_momentum p P,joinThree_divergence,neg_neg]
  ring

theorem quartic_refinement_cancellation {n : ℕ} (p ε : Fin n → R4)
    (c : Fin n → ColorIndex) (S : Finset (Fin n)) (a : ColorIndex) :
    (∑ P : OrderedBinaryPartition S, ∑ Q : TernaryPartition P.val.1,
      bracket a (joinThree (summedCurrent p ε c Q.val.1.1) (summedCurrent p ε c Q.val.1.2)
        (summedCurrent p ε c Q.val.2)) (summedCurrent p ε c P.val.2)) = 0 := by
  rw [sum_quarticRefinement S (fun A B C D =>
    bracket a (joinThree (summedCurrent p ε c A) (summedCurrent p ε c B)
      (summedCurrent p ε c C)) (summedCurrent p ε c D))]
  apply Finset.sum_eq_zero
  intro P _
  have h := joinThree_source_cancellation a (summedCurrent p ε c P.val.1.1.1)
    (summedCurrent p ε c P.val.1.1.2) (summedCurrent p ε c P.val.1.2)
    (summedCurrent p ε c P.val.2)
  linear_combination h

/-- Global nonlinear source cancellation, proved from actual finite refinements. -/
theorem global_source_cancellation {n : ℕ} (p ε : Fin n → R4)
    (c : Fin n → ColorIndex) (S : Finset (Fin n)) (a : ColorIndex) :
    (∑ P : BinaryPartition S,
      (bracket a (nonlinearSource p ε c P.val.1) (summedCurrent p ε c P.val.2) -
       bracket a (summedCurrent p ε c P.val.1) (nonlinearSource p ε c P.val.2))) +
    (∑ P : TernaryPartition S, dot (subsetMomentum p S)
      (joinThree (summedCurrent p ε c P.val.1.1) (summedCurrent p ε c P.val.1.2)
        (summedCurrent p ε c P.val.2) a)) = 0 := by
  have ho : (∑ P : BinaryPartition S,
      (bracket a (nonlinearSource p ε c P.val.1) (summedCurrent p ε c P.val.2) -
       bracket a (summedCurrent p ε c P.val.1) (nonlinearSource p ε c P.val.2))) =
      ∑ P : OrderedBinaryPartition S,
        bracket a (nonlinearSource p ε c P.val.1) (summedCurrent p ε c P.val.2) := by
    rw [sum_orderedBinary S (fun A B => bracket a (nonlinearSource p ε c A) (summedCurrent p ε c B))]
    apply Finset.sum_congr rfl
    intro P _
    rw [bracket_skew a (nonlinearSource p ε c P.val.2) (summedCurrent p ε c P.val.1)]
    ring
  rw [ho]
  simp_rw [bracket_source_expansion]
  rw [Finset.sum_add_distrib,cubic_refinement_cancellation,quartic_refinement_cancellation]
  ring

theorem diagrams_empty {n : ℕ} : diagrams (∅ : Finset (Fin n)) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  have h := ((mem_diagrams _ _).mp ht).2.2
  have hn := tree_leafset_nonempty t
  rw [h] at hn
  exact Finset.not_nonempty_empty hn

theorem amputatedCurrent_singleton {n : ℕ} (p ε : Fin n → R4)
    (c : Fin n → ColorIndex) (i : Fin n) :
    amputatedCurrent p ε c {i} = fun a => if a = c i then ε i else 0 := by
  unfold amputatedCurrent
  rw [diagrams_singleton,Finset.sum_singleton]
  rfl

/-- Every proper internal channel is nonresonant. The full set may be on shell. -/
def InternalChannelsRegular {n : ℕ} (p : Fin n → R4) (S : Finset (Fin n)) : Prop :=
  ∀ A ⊆ S, 2 ≤ A.card → A.card < S.card →
    dot (subsetMomentum p A) (subsetMomentum p A) ≠ 0

/-- General off-shell Ward identity for the actual finite tree sum. Both the
amputated source and propagated current are transverse; no Ward premise is used. -/
theorem currents_transverse {n : ℕ} (p ε : Fin n → R4) (c : Fin n → ColorIndex)
    (S : Finset (Fin n))
    (hp : ∀ i ∈ S, dot (p i) (p i) = 0)
    (hε : ∀ i ∈ S, dot (p i) (ε i) = 0)
    (hP : InternalChannelsRegular p S) :
    Transverse (subsetMomentum p S) (amputatedCurrent p ε c S) ∧
    Transverse (subsetMomentum p S) (summedCurrent p ε c S) := by
  suffices hall : ∀ m : ℕ, ∀ S : Finset (Fin n), S.card = m →
      (∀ i ∈ S, dot (p i) (p i) = 0) → (∀ i ∈ S, dot (p i) (ε i) = 0) →
      InternalChannelsRegular p S →
      Transverse (subsetMomentum p S) (amputatedCurrent p ε c S) ∧
      Transverse (subsetMomentum p S) (summedCurrent p ε c S) from
    hall S.card S rfl hp hε hP
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro S hcard hp hε hP
    by_cases h0 : S.card = 0
    · have hS : S = ∅ := Finset.card_eq_zero.mp h0
      subst S
      simp only [amputatedCurrent,diagrams_empty,Finset.sum_empty]
      have hz : summedCurrent p ε c (∅ : Finset (Fin n)) = 0 := by
        unfold summedCurrent
        rw [Finset.sum_coe_sort,diagrams_empty,Finset.sum_empty]
      rw [hz]
      constructor <;> intro a <;> simp [dot]
    by_cases h1 : S.card = 1
    · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp h1
      rw [amputatedCurrent_singleton,summedCurrent_singleton]
      have hi := hε i (by simp)
      constructor <;> intro a <;> simp only [subsetMomentum,Finset.sum_singleton] <;>
        split_ifs <;> (first | exact hi | simp [dot])
    have hS : 2 ≤ S.card := by omega
    have hT : ∀ A ⊆ S, A.card < S.card → Transverse (subsetMomentum p A) (summedCurrent p ε c A) := by
      intro A hAS hlt
      apply (ih A.card (by omega) A rfl
        (fun i hi => hp i (hAS hi)) (fun i hi => hε i (hAS hi)) ?_).2
      intro B hBA hB hltB
      exact hP B (hBA.trans hAS) hB (hltB.trans hlt)
    have ha : Transverse (subsetMomentum p S) (amputatedCurrent p ε c S) := by
      intro a
      rw [divergence_induction_equation p ε c hS hp hP hT a]
      exact global_source_cancellation p ε c S a
    refine ⟨ha,?_⟩
    rw [summedCurrent_eq p ε c hS]
    intro a
    simp only [Pi.smul_apply,dot_smul_right,ha a,mul_zero]

/-- Arbitrary-multiplicity on-shell Ward identity at the distinguished external
leg, in the actual color-dressed tree model. Internal nonresonance is explicit. -/
theorem amplitude_ward {n : ℕ} (p ε : Fin n → R4) (c : Fin n → ColorIndex)
    (root : Fin n) (hcons : (∑ i, p i) = 0)
    (hp : ∀ i, dot (p i) (p i) = 0)
    (hε : ∀ i, i ≠ root → dot (p i) (ε i) = 0)
    (hP : InternalChannelsRegular p (Finset.univ.erase root)) :
    amplitude p (Function.update ε root (p root)) c root = 0 := by
  have ht : ∀ i ∈ Finset.univ.erase root,
      dot (p i) ((Function.update ε root (p root)) i) = 0 := by
    intro i hi
    have hn : i ≠ root := (Finset.mem_erase.mp hi).1
    simpa only [Function.update_of_ne hn] using hε i hn
  have hw := (currents_transverse p (Function.update ε root (p root)) c
    (Finset.univ.erase root) (fun i _ => hp i) ht hP).1 (c root)
  have hs : subsetMomentum p (Finset.univ.erase root) = -p root := by
    have hh := Finset.sum_erase_add (s := Finset.univ) p (Finset.mem_univ root)
    rw [hcons] at hh
    exact eq_neg_of_add_eq_zero_left hh
  rw [hs] at hw
  have hn (P J : R4) : dot (-P) J = -dot P J := by
    simp only [dot,Pi.neg_apply]
    ring
  rw [hn,neg_eq_zero] at hw
  simp only [amplitude,Function.update_self,hw,Complex.ofReal_zero,mul_zero]

#print axioms global_source_cancellation
#print axioms currents_transverse
#print axioms amplitude_ward
#print axioms nonlinearSource_recursion
#print axioms cubic_refinement_cancellation
end Color.TreeWardTheorem
