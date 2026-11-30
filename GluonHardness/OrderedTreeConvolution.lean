import GluonHardness.TreePartitionRefinement

/-! Exact ordering factors for the rooted Berends–Giele recursion. -/
noncomputable section
namespace Color.OrderedTreeConvolution
open FourGluonSeed TreeAmplitudeModel TreePartitions TreeCurrentRecursion TreePartitionRefinement

def binary {n : ℕ} (p : Fin n → R4) (J : Finset (Fin n) → Current)
    (A B : Finset (Fin n)) : Current :=
  joinTwo (subsetMomentum p A) (subsetMomentum p B) (J A) (J B)

def ternary {n : ℕ} (J : Finset (Fin n) → Current)
    (A B C : Finset (Fin n)) : Current := joinThree (J A) (J B) (J C)

theorem ordered_binary {n : ℕ} (S : Finset (Fin n)) (p : Fin n → R4)
    (J : Finset (Fin n) → Current) :
    (∑ P : OrderedBinaryPartition S, binary p J P.val.1 P.val.2) =
      (2 : ℝ) • ∑ P : BinaryPartition S, binary p J P.val.1 P.val.2 := by
  rw [sum_orderedBinary, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro P _
  rw [show binary p J P.val.2 P.val.1 = binary p J P.val.1 P.val.2 from joinTwo_swap ..,
    two_smul]

theorem ordered_ternary {n : ℕ} (S : Finset (Fin n)) (J : Finset (Fin n) → Current) :
    (∑ P : OrderedBinaryPartition S, ∑ Q : OrderedBinaryPartition P.val.1,
      ternary J Q.val.1 Q.val.2 P.val.2) =
      (6 : ℝ) • ∑ P : TernaryPartition S, ternary J P.val.1.1 P.val.1.2 P.val.2 := by
  have inner (P : OrderedBinaryPartition S) :
      (∑ Q : OrderedBinaryPartition P.val.1, ternary J Q.val.1 Q.val.2 P.val.2) =
      (2 : ℝ) • ∑ Q : BinaryPartition P.val.1, ternary J Q.val.1 Q.val.2 P.val.2 := by
    rw [sum_orderedBinary P.val.1 (fun A B => ternary J A B P.val.2), Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro Q _
    rw [show ternary J Q.val.2 Q.val.1 P.val.2 = ternary J Q.val.1 Q.val.2 P.val.2
      from joinThree_swap_first .., two_smul]
  simp_rw [inner]
  rw [← Finset.smul_sum, sum_cubicRefinement, Finset.smul_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro P _
  let A := P.val.1.1
  let B := P.val.1.2
  let C := P.val.2
  change (2 : ℝ) • (joinThree (J B) (J C) (J A) + joinThree (J A) (J C) (J B) +
    joinThree (J A) (J B) (J C)) = (6 : ℝ) • joinThree (J A) (J B) (J C)
  rw [joinThree_swap_last (J B) (J A) (J C), joinThree_swap_first (J A) (J B) (J C),
    joinThree_swap_last (J A) (J B) (J C)]
  funext a μ
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  ring

/-- The inner cut splits the first block of the outer cut. This enumerates all ordered
triples of nonempty disjoint sets with the prescribed union. -/
theorem physical_recursion {n : ℕ} (p ε : Fin n → R4) (c : Fin n → ColorIndex)
    {S : Finset (Fin n)} (hS : 2 ≤ S.card) :
    amputatedCurrent p ε c S =
      (2 : ℝ)⁻¹ • (∑ P : OrderedBinaryPartition S,
        binary p (summedCurrent p ε c) P.val.1 P.val.2) +
      (6 : ℝ)⁻¹ • (∑ P : OrderedBinaryPartition S,
        ∑ Q : OrderedBinaryPartition P.val.1,
          ternary (summedCurrent p ε c) Q.val.1 Q.val.2 P.val.2) := by
  rw [ordered_binary, ordered_ternary, smul_smul, smul_smul]
  norm_num
  exact current_recursion_nonleaf p ε c hS

end Color.OrderedTreeConvolution
