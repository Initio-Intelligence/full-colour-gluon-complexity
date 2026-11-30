import GluonHardness.NormalizedTreeBounds
import GluonHardness.TreeSoftHomogeneity

/-! An explicit expression realization of the literal tree recursion after
extracting channel and cubic momentum powers. All factor identities are explicit. -/
noncomputable section
namespace Color.TreeQuantitativeExpression
open FourGluonSeed TreeAmplitudeModel NormalizedTreeBounds

structure Factors (n : ℕ) where
  pole : Tree n → ℤ
  cubicPower : Tree n → Tree n → ℤ
  propagator : Tree n → ℝ → ℝ
  leftMomentum : Tree n → Tree n → ℝ → R4
  rightMomentum : Tree n → Tree n → ℝ → R4

def expression {n : ℕ} (F : Factors n) (ε : ℝ → Fin n → R4) (c : Fin n → ColorIndex) :
    Tree n → Expression
  | .leaf i => .leaf (fun t a => if a=c i then ε t i else 0)
  | .cubic T U => .cubic (F.propagator (.cubic T U)) (F.leftMomentum T U)
      (F.rightMomentum T U) (expression F ε c T) (expression F ε c U)
  | .quartic T U V => .quartic (F.propagator (.quartic T U V))
      (expression F ε c T) (expression F ε c U) (expression F ε c V)

def amputatedExpression {n : ℕ} (F : Factors n) (ε : ℝ → Fin n → R4) (c : Fin n → ColorIndex) :
    Tree n → Expression
  | .leaf i => .leaf (fun t a => if a=c i then ε t i else 0)
  | .cubic T U => .cubic (fun _ => 1) (F.leftMomentum T U)
      (F.rightMomentum T U) (expression F ε c T) (expression F ε c U)
  | .quartic T U V => .quartic (fun _ => 1)
      (expression F ε c T) (expression F ε c U) (expression F ε c V)

def cost {n : ℕ} (F : Factors n) : Tree n → ℤ
  | .leaf _ => 0
  | .cubic T U => F.pole (.cubic T U)+cost F T+cost F U-F.cubicPower T U
  | .quartic T U V => F.pole (.quartic T U V)+cost F T+cost F U+cost F V

def amputatedCost {n : ℕ} (F : Factors n) : Tree n → ℤ
  | .leaf _ => 0
  | .cubic T U => cost F T+cost F U-F.cubicPower T U
  | .quartic T U V => cost F T+cost F U+cost F V

def ValidAt {n : ℕ} (F : Factors n) (p : Fin n → R4) (t : ℝ) : Tree n → Prop
  | .leaf _ => True
  | .cubic T U => ValidAt F p t T ∧ ValidAt F p t U ∧
      T.momentum p=t^(F.cubicPower T U) • F.leftMomentum T U t ∧
      U.momentum p=t^(F.cubicPower T U) • F.rightMomentum T U t ∧
      (dot ((Tree.cubic T U).momentum p) ((Tree.cubic T U).momentum p))⁻¹=
        t^(-F.pole (.cubic T U))*F.propagator (.cubic T U) t
  | .quartic T U V => ValidAt F p t T ∧ ValidAt F p t U ∧ ValidAt F p t V ∧
      (dot ((Tree.quartic T U V).momentum p) ((Tree.quartic T U V).momentum p))⁻¹=
        t^(-F.pole (.quartic T U V))*F.propagator (.quartic T U V) t

def AmputatedValidAt {n : ℕ} (F : Factors n) (p : Fin n → R4) (t : ℝ) : Tree n → Prop
  | .leaf _ => True
  | .cubic T U => ValidAt F p t T ∧ ValidAt F p t U ∧
      T.momentum p=t^(F.cubicPower T U) • F.leftMomentum T U t ∧
      U.momentum p=t^(F.cubicPower T U) • F.rightMomentum T U t
  | .quartic T U V => ValidAt F p t T ∧ ValidAt F p t U ∧ ValidAt F p t V

theorem current_eq {n : ℕ} (F : Factors n) (p ε : ℝ → Fin n → R4)
    (c : Fin n → ColorIndex) (T : Tree n) (t : ℝ) (ht : t ≠ 0)
    (h : ValidAt F (p t) t T) :
    T.current (p t) (ε t) c=t^(-cost F T) • (expression F ε c T).eval t := by
  induction T with
  | leaf i => simp [cost,expression,Expression.eval,Tree.current]
  | cubic T U hT hU =>
    obtain ⟨hT',hU',hp,hq,hd⟩ := h
    change (dot ((Tree.cubic T U).momentum (p t)) ((Tree.cubic T U).momentum (p t)))⁻¹ •
      joinTwo (T.momentum (p t)) (U.momentum (p t)) (T.current (p t) (ε t) c)
      (U.current (p t) (ε t) c)=_
    rw [hd,hT hT',hU hU',hp,hq,TreeSoftHomogeneity.joinTwo_scale]
    simp only [expression,Expression.eval,smul_smul]
    congr 1
    rw [← zpow_add₀ ht,← zpow_add₀ ht]
    rw [mul_right_comm,← zpow_add₀ ht]
    congr 1
    simp only [cost]
    ring
  | quartic T U V hT hU hV =>
    obtain ⟨hT',hU',hV',hd⟩ := h
    change (dot ((Tree.quartic T U V).momentum (p t)) ((Tree.quartic T U V).momentum (p t)))⁻¹ •
      joinThree (T.current (p t) (ε t) c) (U.current (p t) (ε t) c)
      (V.current (p t) (ε t) c)=_
    rw [hd,hT hT',hU hU',hV hV',TreeSoftHomogeneity.joinThree_scale]
    simp only [expression,Expression.eval,smul_smul]
    congr 1
    rw [← zpow_add₀ ht,← zpow_add₀ ht]
    rw [mul_right_comm,← zpow_add₀ ht]
    congr 1
    simp only [cost]
    ring

theorem expression_leafCount {n : ℕ} (F : Factors n) (ε : ℝ → Fin n → R4)
    (c : Fin n → ColorIndex) (T : Tree n) : (expression F ε c T).leafCount=T.leaves.length := by
  induction T <;> simp_all [expression,Expression.leafCount,Tree.leaves,Nat.add_assoc]

theorem amputated_eq {n : ℕ} (F : Factors n) (p ε : ℝ → Fin n → R4)
    (c : Fin n → ColorIndex) (T : Tree n) (t : ℝ) (ht : t ≠ 0)
    (h : AmputatedValidAt F (p t) t T) :
    T.amputated (p t) (ε t) c=t^(-amputatedCost F T) • (amputatedExpression F ε c T).eval t := by
  cases T with
  | leaf i => simp [amputatedCost,amputatedExpression,Expression.eval,Tree.amputated]
  | cubic T U =>
    obtain ⟨hT,hU,hp,hq⟩ := h
    simp only [Tree.amputated]
    rw [current_eq F p ε c T t ht hT,current_eq F p ε c U t ht hU,
      hp,hq,TreeSoftHomogeneity.joinTwo_scale]
    simp only [amputatedExpression,Expression.eval,one_smul]
    rw [← zpow_add₀ ht,← zpow_add₀ ht]
    congr 2
    simp only [amputatedCost]
    ring
  | quartic T U V =>
    obtain ⟨hT,hU,hV⟩ := h
    simp only [Tree.amputated]
    rw [current_eq F p ε c T t ht hT,current_eq F p ε c U t ht hU,
      current_eq F p ε c V t ht hV,TreeSoftHomogeneity.joinThree_scale]
    simp only [amputatedExpression,Expression.eval,one_smul]
    rw [← zpow_add₀ ht,← zpow_add₀ ht]
    congr 2
    simp only [amputatedCost]
    ring

theorem expression_scaleCount {n : ℕ} (F : Factors n) (ε : ℝ → Fin n → R4)
    (c : Fin n → ColorIndex) (T : Tree n) : (expression F ε c T).scaleCount=0 := by
  induction T <;> simp_all [expression,Expression.scaleCount]

theorem expression_weight {n : ℕ} (F : Factors n) (ε : ℝ → Fin n → R4)
    (c : Fin n → ColorIndex) (T : Tree n) : (expression F ε c T).weight ≤ 3*T.leaves.length := by
  simpa only [expression_leafCount] using
    weight_le_three_leafCount (expression F ε c T) (expression_scaleCount F ε c T)

theorem amputatedExpression_leafCount {n : ℕ} (F : Factors n) (ε : ℝ → Fin n → R4)
    (c : Fin n → ColorIndex) (T : Tree n) : (amputatedExpression F ε c T).leafCount=T.leaves.length := by
  cases T <;> simp [amputatedExpression,Expression.leafCount,expression_leafCount,Tree.leaves,Nat.add_assoc]

theorem amputatedExpression_scaleCount {n : ℕ} (F : Factors n) (ε : ℝ → Fin n → R4)
    (c : Fin n → ColorIndex) (T : Tree n) : (amputatedExpression F ε c T).scaleCount=0 := by
  cases T <;> simp [amputatedExpression,Expression.scaleCount,expression_scaleCount]

theorem amputatedExpression_weight {n : ℕ} (F : Factors n) (ε : ℝ → Fin n → R4)
    (c : Fin n → ColorIndex) (T : Tree n) : (amputatedExpression F ε c T).weight ≤ 3*T.leaves.length := by
  simpa only [amputatedExpression_leafCount] using
    weight_le_three_leafCount (amputatedExpression F ε c T) (amputatedExpression_scaleCount F ε c T)

def normalizedExpression {n : ℕ} (F : Factors n) (ε : ℝ → Fin n → R4)
    (c : Fin n → ColorIndex) (N : ℤ) (T : Tree n) : Expression :=
  .scale (fun t => t^((N-amputatedCost F T).toNat)) (amputatedExpression F ε c T)

theorem normalized_eq {n : ℕ} (F : Factors n) (p ε : ℝ → Fin n → R4)
    (c : Fin n → ColorIndex) (N : ℤ) (T : Tree n) (hN : amputatedCost F T ≤ N)
    (t : ℝ) (ht : t ≠ 0) (h : AmputatedValidAt F (p t) t T) :
    t^N • T.amputated (p t) (ε t) c=(normalizedExpression F ε c N T).eval t := by
  rw [amputated_eq F p ε c T t ht h,smul_smul,← zpow_add₀ ht]
  simp only [normalizedExpression,Expression.eval]
  have he : ((N-amputatedCost F T).toNat : ℤ)=N-amputatedCost F T := Int.toNat_of_nonneg (by omega)
  rw [← zpow_natCast,he]
  congr 2

theorem normalized_weight {n : ℕ} (F : Factors n) (ε : ℝ → Fin n → R4)
    (c : Fin n → ColorIndex) (N : ℤ) (T : Tree n) :
    (normalizedExpression F ε c N T).weight ≤ 3*T.leaves.length+1 := by
  exact Nat.add_le_add_right (amputatedExpression_weight F ε c T) 1

theorem normalized_error {n : ℕ} (F : Factors n) (p ε : ℝ → Fin n → R4)
    (c : Fin n → ColorIndex) (N : ℤ) (T : Tree n) (hN : amputatedCost F T ≤ N)
    (t K η : ℝ) (ht : t ≠ 0) (hK : 1 ≤ K) (hη : 0 ≤ η)
    (h : AmputatedValidAt F (p t) t T)
    (hc : (normalizedExpression F ε c N T).Controlled t K η) :
    TreeVertexBounds.CurrentBound (t^N • T.amputated (p t) (ε t) c-
      (normalizedExpression F ε c N T).eval 0)
      (((normalizedExpression F ε c N T).weight : ℝ)*
        (cap K)^(normalizedExpression F ε c N T).weight*η) := by
  rw [normalized_eq F p ε c N T hN t ht h]
  exact eval_error _ t K η hK hη hc

#print axioms current_eq
#print axioms expression_weight
#print axioms amputated_eq
#print axioms normalized_error
end Color.TreeQuantitativeExpression
