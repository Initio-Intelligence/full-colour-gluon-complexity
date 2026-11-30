import GluonHardness.TreeAmplitudeModel

/-! Actual tree currents depend only on their external leaf colors. -/
noncomputable section
namespace Color.TreeCurrentSupport
open FourGluonSeed TreeAmplitudeModel

theorem tree_current_congr_colors {n : ℕ} (p ε : Fin n → R4)
    (c d : Fin n → ColorIndex) (T : Tree n) (h : ∀ i ∈ T.leaves, c i = d i) :
    T.current p ε c = T.current p ε d := by
  induction T with
  | leaf i => simp only [Tree.current,h i (by simp [Tree.leaves])]
  | cubic T U hT hU =>
      have hcT := hT (fun i hi => h i (by simp only [Tree.leaves,List.mem_append]; exact Or.inl hi))
      have hcU := hU (fun i hi => h i (by simp only [Tree.leaves,List.mem_append]; exact Or.inr hi))
      simp only [Tree.current,hcT,hcU]
  | quartic T U V hT hU hV =>
      have hcT := hT (fun i hi => h i (by simp only [Tree.leaves,List.mem_append]; exact Or.inl (Or.inl hi)))
      have hcU := hU (fun i hi => h i (by simp only [Tree.leaves,List.mem_append]; exact Or.inl (Or.inr hi)))
      have hcV := hV (fun i hi => h i (by simp only [Tree.leaves,List.mem_append]; exact Or.inr hi))
      simp only [Tree.current,hcT,hcU,hcV]

theorem tree_amputated_congr_colors {n : ℕ} (p ε : Fin n → R4)
    (c d : Fin n → ColorIndex) (T : Tree n) (h : ∀ i ∈ T.leaves, c i = d i) :
    T.amputated p ε c = T.amputated p ε d := by
  cases T with
  | leaf i => simp only [Tree.amputated,h i (by simp [Tree.leaves])]
  | cubic T U =>
      have hcT := tree_current_congr_colors p ε c d T
        (fun i hi => h i (by simp only [Tree.leaves,List.mem_append]; exact Or.inl hi))
      have hcU := tree_current_congr_colors p ε c d U
        (fun i hi => h i (by simp only [Tree.leaves,List.mem_append]; exact Or.inr hi))
      simp only [Tree.amputated,hcT,hcU]
  | quartic T U V =>
      have hcT := tree_current_congr_colors p ε c d T
        (fun i hi => h i (by simp only [Tree.leaves,List.mem_append]; exact Or.inl (Or.inl hi)))
      have hcU := tree_current_congr_colors p ε c d U
        (fun i hi => h i (by simp only [Tree.leaves,List.mem_append]; exact Or.inl (Or.inr hi)))
      have hcV := tree_current_congr_colors p ε c d V
        (fun i hi => h i (by simp only [Tree.leaves,List.mem_append]; exact Or.inr hi))
      simp only [Tree.amputated,hcT,hcU,hcV]

theorem amputatedCurrent_congr_colors {n : ℕ} (p ε : Fin n → R4)
    (c d : Fin n → ColorIndex) (S : Finset (Fin n)) (h : ∀ i ∈ S, c i = d i) :
    amputatedCurrent p ε c S = amputatedCurrent p ε d S := by
  unfold amputatedCurrent
  apply Finset.sum_congr rfl
  intro T hT
  have hS := ((mem_diagrams _ _).mp hT).2.2
  apply tree_amputated_congr_colors
  intro i hi
  apply h i
  rw [← hS]
  exact List.mem_toFinset.mpr hi

theorem amputatedCurrent_update_outside {n : ℕ} (p ε : Fin n → R4)
    (c : Fin n → ColorIndex) (S : Finset (Fin n)) (i : Fin n) (b : ColorIndex)
    (hi : i ∉ S) :
    amputatedCurrent p ε (Function.update c i b) S = amputatedCurrent p ε c S := by
  apply amputatedCurrent_congr_colors
  intro j hj
  have hji : j ≠ i := by intro h; subst j; exact hi hj
  exact Function.update_of_ne hji b c

#print axioms amputatedCurrent_congr_colors
#print axioms amputatedCurrent_update_outside
end Color.TreeCurrentSupport
