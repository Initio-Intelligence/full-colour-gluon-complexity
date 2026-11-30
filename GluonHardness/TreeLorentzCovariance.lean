import GluonHardness.TreeAmplitudeModel

namespace Color.TreeLorentzCovariance
open FourGluonSeed TreeAmplitudeModel
variable (T : R4 →ₗ[ℝ] R4) (hT : ∀ x y, dot (T x) (T y)=dot x y)

private theorem cubic_form (p q r B C : R4) :
    cubicCurrent p q r B C = dot B C • (p-q) + dot B (q-r) • C + dot C (r-p) • B := rfl

private theorem quartic_form (a b c d : ColorIndex) (B C D : R4) :
    quarticVertex a b c d B C D = ∑ e : ColorIndex,
      ((structureConstant a b e*structureConstant c d e) • (dot B D • C-dot B C • D) +
      (structureConstant a c e*structureConstant b d e) • (dot C D • B-dot B C • D) +
      (structureConstant a d e*structureConstant b c e) • (dot C D • B-dot B D • C)) := by
  funext μ
  simp only [quarticVertex,Finset.sum_apply,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro e _
  ring

include hT
theorem cubic_map (a b c : ColorIndex) (p q B C : R4) :
    T (cubicVertex a b c p q B C) = cubicVertex a b c (T p) (T q) (T B) (T C) := by
  have hc (p q r : R4) : T (cubicCurrent p q r B C)=cubicCurrent (T p) (T q) (T r) (T B) (T C) := by
    have hs (u v w : R4) : dot (T u) (T v-T w)=dot u (v-w) := by rw [←map_sub,hT]
    simp only [cubic_form,map_add,map_smul,map_sub,hT,hs]
  simp only [cubicVertex,map_smul,hc,map_neg,map_add]

theorem quartic_map (a b c d : ColorIndex) (B C D : R4) :
    T (quarticVertex a b c d B C D)=quarticVertex a b c d (T B) (T C) (T D) := by
  simp [quartic_form,hT,map_smul,map_sum,map_add,map_sub]

theorem join_two (p q : R4) (B C : Current) (a : ColorIndex) :
    T (joinTwo p q B C a)=joinTwo (T p) (T q) (fun k => T (B k)) (fun k => T (C k)) a := by
  simp [joinTwo,map_sum,cubic_map T hT]

theorem join_three (B C D : Current) (a : ColorIndex) :
    T (joinThree B C D a)=joinThree (fun k => T (B k)) (fun k => T (C k)) (fun k => T (D k)) a := by
  simp [joinThree,map_sum,quartic_map T hT]

omit hT in
theorem momentum_map {n : ℕ} (t : Tree n) (p : Fin n → R4) :
    t.momentum (fun i => T (p i))=T (t.momentum p) := by
  induction t <;> simp [Tree.momentum, *]

theorem current_map {n : ℕ} (t : Tree n) (p ε : Fin n → R4) (c : Fin n → ColorIndex) :
    t.current (fun i => T (p i)) (fun i => T (ε i)) c = fun a => T (t.current p ε c a) := by
  induction t with
  | leaf => funext a; simp only [Tree.current]; split <;> simp
  | cubic t u it iu =>
    funext a
    simp only [Tree.current,it,iu,momentum_map,←map_add,hT,Pi.smul_apply,map_smul,join_two T hT]
  | quartic t u v it iu iv =>
    funext a
    simp only [Tree.current,it,iu,iv,momentum_map,←map_add,hT,Pi.smul_apply,map_smul,join_three T hT]

theorem amputated_map {n : ℕ} (t : Tree n) (p ε : Fin n → R4) (c : Fin n → ColorIndex) :
    t.amputated (fun i => T (p i)) (fun i => T (ε i)) c = fun a => T (t.amputated p ε c a) := by
  cases t with
  | leaf => funext a; simp only [Tree.amputated]; split <;> simp
  | cubic t u => funext a; simp only [Tree.amputated,current_map T hT,momentum_map,join_two T hT]
  | quartic t u v => funext a; simp only [Tree.amputated,current_map T hT,join_three T hT]

theorem amplitude_map {n : ℕ} (p ε : Fin n → R4) (c : Fin n → ColorIndex) (r : Fin n) :
    amplitude (fun i => T (p i)) (fun i => T (ε i)) c r = amplitude p ε c r := by
  simp only [amplitude,amputatedCurrent,Finset.sum_apply,amputated_map T hT,←map_sum,hT]

end Color.TreeLorentzCovariance
