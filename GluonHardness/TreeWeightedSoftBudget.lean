import GluonHardness.TreeChannelDiagramBridge

/-! Sum actual tree pole budgets over nested hard sets for diagonal soft energies.
The identification with leading channel valuations is a separate algebraic step. -/
noncomputable section
namespace Color.TreeWeightedSoftBudget
open TreeAmplitudeModel TreePartitions TreeSoftPowerBudget TreeChannelDiagramBridge
open scoped BigOperators

def hardSet {m : ℕ} (j : Fin m) : Finset (Fin (4+m)) :=
  Finset.Iio ⟨4+j.val,by omega⟩

theorem hardSet_card {m : ℕ} (j : Fin m) : (hardSet j).card = 4+j.val := by
  simp [hardSet,Fin.card_Iio]

theorem root_mem {m : ℕ} (j : Fin m) : (0 : Fin (4+m)) ∈ hardSet j := by
  simp [hardSet,Fin.lt_def]

theorem support_hard_card {m : ℕ} (j : Fin m) :
    ((Finset.univ.erase (0 : Fin (4+m))) ∩ hardSet j).card = 3+j.val := by
  rw [hard_support_card _ _ (root_mem j),hardSet_card]
  omega

theorem support_soft_card {m : ℕ} (j : Fin m) :
    ((Finset.univ.erase (0 : Fin (4+m))) \ hardSet j).card = m-j.val := by
  have he : (Finset.univ.erase (0 : Fin (4+m))) \ hardSet j = (hardSet j)ᶜ := by
    ext i
    simp only [Finset.mem_sdiff,Finset.mem_erase,Finset.mem_univ,Finset.mem_compl,and_true]
    constructor
    · exact fun h => h.2
    · intro hi
      exact ⟨fun he => hi (he ▸ root_mem j),hi⟩
  rw [he,Finset.card_compl,hardSet_card,Fintype.card_fin]
  omega

theorem threshold_budget {m : ℕ} (j : Fin m)
    (T : Diagram (Finset.univ.erase (0 : Fin (4+m)))) :
    amputatedPoleCost (hardSet j) (3+j.val) T.val ≤ (m : ℤ)-j.val := by
  have h := diagram_amputatedPoleCost_bound (hardSet j) (Finset.univ.erase (0 : Fin (4+m)))
    (by rw [support_hard_card]; omega) T
  rw [support_hard_card,support_soft_card] at h
  simpa only [Nat.cast_sub (Nat.le_of_lt j.isLt)] using h

theorem twice_weight_sum (m : ℕ) :
    2*(∑ j : Fin m, ((m : ℤ)-j.val)) = (m : ℤ)*(m+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_succ]
    have he : (∑ j : Fin m, (((m+1 : ℕ) : ℤ)-(j.succ.val : ℤ))) =
        ∑ j : Fin m, ((m : ℤ)-j.val) := by
      apply Finset.sum_congr rfl
      intro j _
      simp
    rw [he]
    simp only [Fin.val_zero,Nat.cast_add,Nat.cast_one,Nat.cast_zero,sub_zero]
    nlinarith

theorem diagonal_budget {m : ℕ}
    (T : Diagram (Finset.univ.erase (0 : Fin (4+m)))) :
    (∑ j : Fin m, amputatedPoleCost (hardSet j) (3+j.val) T.val) ≤
      ((m : ℤ)*(m+1))/2 := by
  have h := Finset.sum_le_sum (fun (j : Fin m) (_ : j ∈ Finset.univ) => threshold_budget j T)
  have he := twice_weight_sum m
  omega

#print axioms threshold_budget
#print axioms twice_weight_sum
#print axioms diagonal_budget
end Color.TreeWeightedSoftBudget
