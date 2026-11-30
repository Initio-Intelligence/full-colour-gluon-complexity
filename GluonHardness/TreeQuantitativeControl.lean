import GluonHardness.TreeQuantitativeExpression
import GluonHardness.PolynomialFactorControl

/-! Local control assumptions propagate to the explicit normalized tree. -/
noncomputable section
namespace Color.TreeQuantitativeControl
open FourGluonSeed TreeAmplitudeModel NormalizedTreeBounds TreeQuantitativeExpression

theorem power_control (r : ℕ) (t : ℝ) (ht : |t| ≤ 1) :
    ScalarControl (fun x => x^r) t (r+1) |t| := by
  have hc : ∀ i, |((Polynomial.X : Polynomial ℝ)^r).coeff i| ≤ (1 : ℝ) := by
    intro i
    rw [Polynomial.coeff_X_pow]
    split_ifs <;> norm_num
  simpa using PolynomialFactorControl.polynomial_control (Polynomial.X^r) r 1
    (by simp) (by norm_num) hc t ht

theorem one_control (t K η : ℝ) (hK : 1 ≤ K) (hη : 0 ≤ η) :
    ScalarControl (fun _ => 1) t K η := by
  refine ⟨by simpa using hK,by simpa using hK,?_⟩
  simp only [sub_self,abs_zero]
  exact mul_nonneg (by linarith) hη

theorem leaf_control {n : ℕ} (ε : ℝ → Fin n → R4) (c : Fin n → ColorIndex)
    (i : Fin n) (t K η : ℝ) (hK : 0 ≤ K) (hη : 0 ≤ η)
    (hε : VectorControl (fun x => ε x i) t K η) :
    LeafControl (fun x a => if a=c i then ε x i else 0) t K η := by
  refine ⟨?_,?_,?_⟩ <;> intro a μ <;> by_cases ha : a=c i
  · simpa only [ha,ite_true] using hε.value μ
  · simpa only [ha,ite_false,Pi.zero_apply,abs_zero] using hK
  · simpa only [ha,ite_true] using hε.origin μ
  · simpa only [ha,ite_false,Pi.zero_apply,abs_zero] using hK
  · simpa only [ha,ite_true,Pi.sub_apply] using hε.difference μ
  · simpa only [ha,ite_false,Pi.sub_apply,Pi.zero_apply,sub_self,abs_zero] using mul_nonneg hK hη

def ControlledFactors {n : ℕ} (F : Factors n) (ε : ℝ → Fin n → R4)
    (t K η : ℝ) : Tree n → Prop
  | .leaf i => VectorControl (fun x => ε x i) t K η
  | .cubic T U => ScalarControl (F.propagator (.cubic T U)) t K η ∧
      VectorControl (F.leftMomentum T U) t K η ∧ VectorControl (F.rightMomentum T U) t K η ∧
      ControlledFactors F ε t K η T ∧ ControlledFactors F ε t K η U
  | .quartic T U V => ScalarControl (F.propagator (.quartic T U V)) t K η ∧
      ControlledFactors F ε t K η T ∧ ControlledFactors F ε t K η U ∧ ControlledFactors F ε t K η V

def AmputatedControlledFactors {n : ℕ} (F : Factors n) (ε : ℝ → Fin n → R4)
    (t K η : ℝ) : Tree n → Prop
  | .leaf i => VectorControl (fun x => ε x i) t K η
  | .cubic T U => VectorControl (F.leftMomentum T U) t K η ∧ VectorControl (F.rightMomentum T U) t K η ∧
      ControlledFactors F ε t K η T ∧ ControlledFactors F ε t K η U
  | .quartic T U V => ControlledFactors F ε t K η T ∧ ControlledFactors F ε t K η U ∧
      ControlledFactors F ε t K η V

theorem expression_controlled {n : ℕ} (F : Factors n) (ε : ℝ → Fin n → R4)
    (c : Fin n → ColorIndex) (t K η : ℝ) (hK : 0 ≤ K) (hη : 0 ≤ η)
    (T : Tree n) (h : ControlledFactors F ε t K η T) : (expression F ε c T).Controlled t K η := by
  induction T with
  | leaf i => exact leaf_control ε c i t K η hK hη h
  | cubic T U hT hU => exact ⟨h.1,h.2.1,h.2.2.1,hT h.2.2.2.1,hU h.2.2.2.2⟩
  | quartic T U V hT hU hV => exact ⟨h.1,hT h.2.1,hU h.2.2.1,hV h.2.2.2⟩

theorem amputated_controlled {n : ℕ} (F : Factors n) (ε : ℝ → Fin n → R4)
    (c : Fin n → ColorIndex) (t K η : ℝ) (hK : 1 ≤ K) (hη : 0 ≤ η)
    (T : Tree n) (h : AmputatedControlledFactors F ε t K η T) :
    (amputatedExpression F ε c T).Controlled t K η := by
  have hc := expression_controlled F ε c t K η (by linarith) hη
  cases T with
  | leaf i => exact leaf_control ε c i t K η (by linarith) hη h
  | cubic T U => exact ⟨one_control t K η hK hη,h.1,h.2.1,hc T h.2.2.1,hc U h.2.2.2⟩
  | quartic T U V => exact ⟨one_control t K η hK hη,hc T h.1,hc U h.2.1,hc V h.2.2⟩

theorem normalized_controlled {n : ℕ} (F : Factors n) (ε : ℝ → Fin n → R4)
    (c : Fin n → ColorIndex) (N : ℤ) (t K : ℝ) (hK : 1 ≤ K) (ht : |t| ≤ 1)
    (T : Tree n) (h : AmputatedControlledFactors F ε t K |t| T)
    (hp : ((N-amputatedCost F T).toNat : ℝ)+1 ≤ K) :
    (normalizedExpression F ε c N T).Controlled t K |t| := by
  refine ⟨?_,amputated_controlled F ε c t K |t| hK (abs_nonneg t) T h⟩
  exact PolynomialFactorControl.scalar_mono (power_control _ t ht) hp (abs_nonneg t)

#print axioms power_control
#print axioms normalized_controlled
end Color.TreeQuantitativeControl
