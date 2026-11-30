import GluonHardness.CountingWheelLocal

/-! Exact fibers of the corrected counting wheel. The selected and unselected
states have different, explicitly counted multiplicities. -/
noncomputable section
namespace CountingWheelLocal
set_option maxHeartbeats 800000
variable {α : Type*} [DecidableEq α]

abbrev SelectedData (α : Type*) := Σ a : α, Fin 3 → {b : α // b ≠ a}

def selectedEquiv : SelectedData α ≃ {c : Fin 7 → α // SelectedPattern c} where
  toFun x := ⟨![x.1, x.1, (x.2 0).1, x.1, (x.2 1).1, x.1, (x.2 2).1],
    by simp [SelectedPattern, (x.2 0).2, (x.2 1).2, (x.2 2).2]⟩
  invFun c := ⟨c.1 0, ![⟨c.1 2, c.2.2.2.2.1⟩, ⟨c.1 4, c.2.2.2.2.2.1⟩,
    ⟨c.1 6, c.2.2.2.2.2.2⟩]⟩
  left_inv x := by
    rcases x with ⟨a, f⟩
    have hf : ![f 0, f 1, f 2] = f := by
      funext i
      fin_cases i <;> rfl
    change (⟨a, ![f 0, f 1, f 2]⟩ : SelectedData α) = ⟨a,f⟩
    rw [hf]
  right_inv c := by
    apply Subtype.ext
    funext i
    rcases c.2 with ⟨h1,h3,h5,h2,h4,h6⟩
    fin_cases i <;> simp_all

def unselectedEquiv : (Fin 4 ↪ α) ≃ {c : Fin 7 → α // UnselectedPattern c} where
  toFun x := ⟨![x 0, x 1, x 0, x 2, x 0, x 3, x 0], by
    simp [UnselectedPattern, DistinctCorners, x.injective.ne (by decide : (1 : Fin 4) ≠ 0),
      x.injective.ne (by decide : (2 : Fin 4) ≠ 0),
      x.injective.ne (by decide : (3 : Fin 4) ≠ 0),
      x.injective.ne (by decide : (1 : Fin 4) ≠ 2),
      x.injective.ne (by decide : (2 : Fin 4) ≠ 3),
      x.injective.ne (by decide : (3 : Fin 4) ≠ 1)]⟩
  invFun c := ⟨![c.1 0, c.1 1, c.1 3, c.1 5], by
    intro i j h
    rcases c.2 with ⟨h2,h4,h6,h1,h3,h5,h13,h35,h51⟩
    fin_cases i <;> fin_cases j <;> simp_all [ne_comm]⟩
  left_inv x := by
    ext i
    fin_cases i <;> rfl
  right_inv c := by
    apply Subtype.ext
    funext i
    change ![c.1 0,c.1 1,c.1 0,c.1 3,c.1 0,c.1 5,c.1 0] i = c.1 i
    rcases c.2 with ⟨h2,h4,h6,h1,h3,h5,hd⟩
    fin_cases i <;> simp_all

theorem selected_card [Fintype α] :
    Fintype.card {c : Fin 7 → α // score c = 12 ∧ c 0 = c 1} =
      Fintype.card α * (Fintype.card α - 1)^3 := by
  classical
  let ep : {c : Fin 7 → α // score c = 12 ∧ c 0 = c 1} ≃
      {c : Fin 7 → α // SelectedPattern c} :=
    Equiv.subtypeEquivRight selected_pattern_iff
  rw [Fintype.card_congr ep, ← Fintype.card_congr selectedEquiv]
  change Fintype.card (Σ a : α, Fin 3 → {b : α // b ≠ a}) = _
  simp [Fintype.card_sigma, Fintype.card_fun, Fintype.card_subtype_compl,
    Fintype.card_subtype_eq, Finset.sum_const, Nat.mul_comm]

theorem unselected_card [Fintype α] :
    Fintype.card {c : Fin 7 → α // score c = 12 ∧ c 0 ≠ c 1} =
      (Fintype.card α).descFactorial 4 := by
  classical
  let ep : {c : Fin 7 → α // score c = 12 ∧ c 0 ≠ c 1} ≃
      {c : Fin 7 → α // UnselectedPattern c} :=
    Equiv.subtypeEquivRight unselected_pattern_iff
  rw [Fintype.card_congr ep, ← Fintype.card_congr unselectedEquiv,
    Fintype.card_embedding_eq, Fintype.card_fin]

theorem selected_card_64 :
    Fintype.card {c : Fin 7 → Fin 64 // score c = 12 ∧ c 0 = c 1} = 16003008 := by
  rw [selected_card]
  norm_num

theorem unselected_card_64 :
    Fintype.card {c : Fin 7 → Fin 64 // score c = 12 ∧ c 0 ≠ c 1} = 15249024 := by
  rw [unselected_card]
  norm_num [Nat.descFactorial]

#print axioms selected_card
#print axioms unselected_card
#print axioms selected_card_64
#print axioms unselected_card_64
end CountingWheelLocal
