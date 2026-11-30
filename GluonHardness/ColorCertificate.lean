import GluonHardness.ColorData

namespace Color

/- G uses zero-based color labels here: G 0 1 2 = 2. -/
def X : Tensor4 := fun a b c d => sum8 fun e => ZRoot3.mul (G a c e) (G b d e)
def F : Tensor4 := fun a b c d => sum8 fun e => ZRoot3.mul (G a b e) (G c d e)
def D2 : Tensor4 := fun a b c d => sum8 fun e => ZRoot3.mul (D a b e) (D c d e)

def Y : Tensor4 := fun a b c d => compose (compose X X) X a c b d

def gadgetRHS : Tensor4 :=
  tensorAdd (tensorScale 160 identity)
  (tensorAdd (tensorScale 16 swap)
  (tensorAdd (tensorScale 32 cupCap)
  (tensorAdd (tensorScale 30 F) (tensorScale 2 D2))))

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem X_checked_row0 : ∀ b c d : ColorIndex,
    (X) 0 b c d = (XTable) 0 b c d := by decide

theorem X_checked_row1 : ∀ b c d : ColorIndex,
    (X) 1 b c d = (XTable) 1 b c d := by decide

theorem X_checked_row2 : ∀ b c d : ColorIndex,
    (X) 2 b c d = (XTable) 2 b c d := by decide

theorem X_checked_row3 : ∀ b c d : ColorIndex,
    (X) 3 b c d = (XTable) 3 b c d := by decide

theorem X_checked_row4 : ∀ b c d : ColorIndex,
    (X) 4 b c d = (XTable) 4 b c d := by decide

theorem X_checked_row5 : ∀ b c d : ColorIndex,
    (X) 5 b c d = (XTable) 5 b c d := by decide

theorem X_checked_row6 : ∀ b c d : ColorIndex,
    (X) 6 b c d = (XTable) 6 b c d := by decide

theorem X_checked_row7 : ∀ b c d : ColorIndex,
    (X) 7 b c d = (XTable) 7 b c d := by decide

theorem X_checked : (X) = (XTable) := by
  funext a b c d
  have ha := colorIndex_cases a
  rcases ha with ha | ha | ha | ha | ha | ha | ha | ha
  · subst a
    exact X_checked_row0 b c d
  · subst a
    exact X_checked_row1 b c d
  · subst a
    exact X_checked_row2 b c d
  · subst a
    exact X_checked_row3 b c d
  · subst a
    exact X_checked_row4 b c d
  · subst a
    exact X_checked_row5 b c d
  · subst a
    exact X_checked_row6 b c d
  · subst a
    exact X_checked_row7 b c d

theorem F_checked_row0 : ∀ b c d : ColorIndex,
    (F) 0 b c d = (FTable) 0 b c d := by decide

theorem F_checked_row1 : ∀ b c d : ColorIndex,
    (F) 1 b c d = (FTable) 1 b c d := by decide

theorem F_checked_row2 : ∀ b c d : ColorIndex,
    (F) 2 b c d = (FTable) 2 b c d := by decide

theorem F_checked_row3 : ∀ b c d : ColorIndex,
    (F) 3 b c d = (FTable) 3 b c d := by decide

theorem F_checked_row4 : ∀ b c d : ColorIndex,
    (F) 4 b c d = (FTable) 4 b c d := by decide

theorem F_checked_row5 : ∀ b c d : ColorIndex,
    (F) 5 b c d = (FTable) 5 b c d := by decide

theorem F_checked_row6 : ∀ b c d : ColorIndex,
    (F) 6 b c d = (FTable) 6 b c d := by decide

theorem F_checked_row7 : ∀ b c d : ColorIndex,
    (F) 7 b c d = (FTable) 7 b c d := by decide

theorem F_checked : (F) = (FTable) := by
  funext a b c d
  have ha := colorIndex_cases a
  rcases ha with ha | ha | ha | ha | ha | ha | ha | ha
  · subst a
    exact F_checked_row0 b c d
  · subst a
    exact F_checked_row1 b c d
  · subst a
    exact F_checked_row2 b c d
  · subst a
    exact F_checked_row3 b c d
  · subst a
    exact F_checked_row4 b c d
  · subst a
    exact F_checked_row5 b c d
  · subst a
    exact F_checked_row6 b c d
  · subst a
    exact F_checked_row7 b c d

theorem D2_checked_row0 : ∀ b c d : ColorIndex,
    (D2) 0 b c d = (D2Table) 0 b c d := by decide

theorem D2_checked_row1 : ∀ b c d : ColorIndex,
    (D2) 1 b c d = (D2Table) 1 b c d := by decide

theorem D2_checked_row2 : ∀ b c d : ColorIndex,
    (D2) 2 b c d = (D2Table) 2 b c d := by decide

theorem D2_checked_row3 : ∀ b c d : ColorIndex,
    (D2) 3 b c d = (D2Table) 3 b c d := by decide

theorem D2_checked_row4 : ∀ b c d : ColorIndex,
    (D2) 4 b c d = (D2Table) 4 b c d := by decide

theorem D2_checked_row5 : ∀ b c d : ColorIndex,
    (D2) 5 b c d = (D2Table) 5 b c d := by decide

theorem D2_checked_row6 : ∀ b c d : ColorIndex,
    (D2) 6 b c d = (D2Table) 6 b c d := by decide

theorem D2_checked_row7 : ∀ b c d : ColorIndex,
    (D2) 7 b c d = (D2Table) 7 b c d := by decide

theorem D2_checked : (D2) = (D2Table) := by
  funext a b c d
  have ha := colorIndex_cases a
  rcases ha with ha | ha | ha | ha | ha | ha | ha | ha
  · subst a
    exact D2_checked_row0 b c d
  · subst a
    exact D2_checked_row1 b c d
  · subst a
    exact D2_checked_row2 b c d
  · subst a
    exact D2_checked_row3 b c d
  · subst a
    exact D2_checked_row4 b c d
  · subst a
    exact D2_checked_row5 b c d
  · subst a
    exact D2_checked_row6 b c d
  · subst a
    exact D2_checked_row7 b c d

theorem X2_checked_row0 : ∀ b c d : ColorIndex,
    (compose XTable XTable) 0 b c d = (X2Table) 0 b c d := by decide

theorem X2_checked_row1 : ∀ b c d : ColorIndex,
    (compose XTable XTable) 1 b c d = (X2Table) 1 b c d := by decide

theorem X2_checked_row2 : ∀ b c d : ColorIndex,
    (compose XTable XTable) 2 b c d = (X2Table) 2 b c d := by decide

theorem X2_checked_row3 : ∀ b c d : ColorIndex,
    (compose XTable XTable) 3 b c d = (X2Table) 3 b c d := by decide

theorem X2_checked_row4 : ∀ b c d : ColorIndex,
    (compose XTable XTable) 4 b c d = (X2Table) 4 b c d := by decide

theorem X2_checked_row5 : ∀ b c d : ColorIndex,
    (compose XTable XTable) 5 b c d = (X2Table) 5 b c d := by decide

theorem X2_checked_row6 : ∀ b c d : ColorIndex,
    (compose XTable XTable) 6 b c d = (X2Table) 6 b c d := by decide

theorem X2_checked_row7 : ∀ b c d : ColorIndex,
    (compose XTable XTable) 7 b c d = (X2Table) 7 b c d := by decide

theorem X2_checked : (compose XTable XTable) = (X2Table) := by
  funext a b c d
  have ha := colorIndex_cases a
  rcases ha with ha | ha | ha | ha | ha | ha | ha | ha
  · subst a
    exact X2_checked_row0 b c d
  · subst a
    exact X2_checked_row1 b c d
  · subst a
    exact X2_checked_row2 b c d
  · subst a
    exact X2_checked_row3 b c d
  · subst a
    exact X2_checked_row4 b c d
  · subst a
    exact X2_checked_row5 b c d
  · subst a
    exact X2_checked_row6 b c d
  · subst a
    exact X2_checked_row7 b c d

theorem X3_checked_row0 : ∀ b c d : ColorIndex,
    (compose X2Table XTable) 0 b c d = (X3Table) 0 b c d := by decide

theorem X3_checked_row1 : ∀ b c d : ColorIndex,
    (compose X2Table XTable) 1 b c d = (X3Table) 1 b c d := by decide

theorem X3_checked_row2 : ∀ b c d : ColorIndex,
    (compose X2Table XTable) 2 b c d = (X3Table) 2 b c d := by decide

theorem X3_checked_row3 : ∀ b c d : ColorIndex,
    (compose X2Table XTable) 3 b c d = (X3Table) 3 b c d := by decide

theorem X3_checked_row4 : ∀ b c d : ColorIndex,
    (compose X2Table XTable) 4 b c d = (X3Table) 4 b c d := by decide

theorem X3_checked_row5 : ∀ b c d : ColorIndex,
    (compose X2Table XTable) 5 b c d = (X3Table) 5 b c d := by decide

theorem X3_checked_row6 : ∀ b c d : ColorIndex,
    (compose X2Table XTable) 6 b c d = (X3Table) 6 b c d := by decide

theorem X3_checked_row7 : ∀ b c d : ColorIndex,
    (compose X2Table XTable) 7 b c d = (X3Table) 7 b c d := by decide

theorem X3_checked : (compose X2Table XTable) = (X3Table) := by
  funext a b c d
  have ha := colorIndex_cases a
  rcases ha with ha | ha | ha | ha | ha | ha | ha | ha
  · subst a
    exact X3_checked_row0 b c d
  · subst a
    exact X3_checked_row1 b c d
  · subst a
    exact X3_checked_row2 b c d
  · subst a
    exact X3_checked_row3 b c d
  · subst a
    exact X3_checked_row4 b c d
  · subst a
    exact X3_checked_row5 b c d
  · subst a
    exact X3_checked_row6 b c d
  · subst a
    exact X3_checked_row7 b c d

theorem Y_checked : Y = fun a b c d => X3Table a c b d := by
  unfold Y
  rw [X_checked, X2_checked, X3_checked]

theorem gadget_table_checked_row0 : ∀ b c d : ColorIndex,
    (fun a b c d => X3Table a c b d) 0 b c d = (tensorAdd (tensorScale 160 identity) (tensorAdd (tensorScale 16 swap) (tensorAdd (tensorScale 32 cupCap) (tensorAdd (tensorScale 30 FTable) (tensorScale 2 D2Table))))) 0 b c d := by decide

theorem gadget_table_checked_row1 : ∀ b c d : ColorIndex,
    (fun a b c d => X3Table a c b d) 1 b c d = (tensorAdd (tensorScale 160 identity) (tensorAdd (tensorScale 16 swap) (tensorAdd (tensorScale 32 cupCap) (tensorAdd (tensorScale 30 FTable) (tensorScale 2 D2Table))))) 1 b c d := by decide

theorem gadget_table_checked_row2 : ∀ b c d : ColorIndex,
    (fun a b c d => X3Table a c b d) 2 b c d = (tensorAdd (tensorScale 160 identity) (tensorAdd (tensorScale 16 swap) (tensorAdd (tensorScale 32 cupCap) (tensorAdd (tensorScale 30 FTable) (tensorScale 2 D2Table))))) 2 b c d := by decide

theorem gadget_table_checked_row3 : ∀ b c d : ColorIndex,
    (fun a b c d => X3Table a c b d) 3 b c d = (tensorAdd (tensorScale 160 identity) (tensorAdd (tensorScale 16 swap) (tensorAdd (tensorScale 32 cupCap) (tensorAdd (tensorScale 30 FTable) (tensorScale 2 D2Table))))) 3 b c d := by decide

theorem gadget_table_checked_row4 : ∀ b c d : ColorIndex,
    (fun a b c d => X3Table a c b d) 4 b c d = (tensorAdd (tensorScale 160 identity) (tensorAdd (tensorScale 16 swap) (tensorAdd (tensorScale 32 cupCap) (tensorAdd (tensorScale 30 FTable) (tensorScale 2 D2Table))))) 4 b c d := by decide

theorem gadget_table_checked_row5 : ∀ b c d : ColorIndex,
    (fun a b c d => X3Table a c b d) 5 b c d = (tensorAdd (tensorScale 160 identity) (tensorAdd (tensorScale 16 swap) (tensorAdd (tensorScale 32 cupCap) (tensorAdd (tensorScale 30 FTable) (tensorScale 2 D2Table))))) 5 b c d := by decide

theorem gadget_table_checked_row6 : ∀ b c d : ColorIndex,
    (fun a b c d => X3Table a c b d) 6 b c d = (tensorAdd (tensorScale 160 identity) (tensorAdd (tensorScale 16 swap) (tensorAdd (tensorScale 32 cupCap) (tensorAdd (tensorScale 30 FTable) (tensorScale 2 D2Table))))) 6 b c d := by decide

theorem gadget_table_checked_row7 : ∀ b c d : ColorIndex,
    (fun a b c d => X3Table a c b d) 7 b c d = (tensorAdd (tensorScale 160 identity) (tensorAdd (tensorScale 16 swap) (tensorAdd (tensorScale 32 cupCap) (tensorAdd (tensorScale 30 FTable) (tensorScale 2 D2Table))))) 7 b c d := by decide

theorem gadget_table_checked : (fun a b c d => X3Table a c b d) = (tensorAdd (tensorScale 160 identity) (tensorAdd (tensorScale 16 swap) (tensorAdd (tensorScale 32 cupCap) (tensorAdd (tensorScale 30 FTable) (tensorScale 2 D2Table))))) := by
  funext a b c d
  have ha := colorIndex_cases a
  rcases ha with ha | ha | ha | ha | ha | ha | ha | ha
  · subst a
    exact gadget_table_checked_row0 b c d
  · subst a
    exact gadget_table_checked_row1 b c d
  · subst a
    exact gadget_table_checked_row2 b c d
  · subst a
    exact gadget_table_checked_row3 b c d
  · subst a
    exact gadget_table_checked_row4 b c d
  · subst a
    exact gadget_table_checked_row5 b c d
  · subst a
    exact gadget_table_checked_row6 b c d
  · subst a
    exact gadget_table_checked_row7 b c d

theorem six_vertex_gadget_identity : Y = gadgetRHS := by
  rw [Y_checked, gadget_table_checked]
  unfold gadgetRHS
  rw [F_checked, D2_checked]

#print axioms six_vertex_gadget_identity

end Color
